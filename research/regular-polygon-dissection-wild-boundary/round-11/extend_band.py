#!/usr/bin/env python3
"""Extend R11 through 1/n <= d < 1/(n-1), retaining every unresolved box.
Run from any location, e.g. python3 extend_band.py 6 fresh-output --jobs 4.
Only center/physical rejection is experimental; R6/R8 supply the exhaustive
input list for this finite period band, R10 and odd-m arithmetic remove two
subfamilies. Exits 1 and leaves the residue files if the band is not closed.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parent

def run(cmd, out, log, timeout=360):
    with out.open("w") as output, log.open("w") as error:
        subprocess.run([str(x) for x in cmd], stdout=output, stderr=error,
                       check=True, timeout=timeout)
    lines = log.read_text().splitlines()
    return lines[-1] if lines else ""

def stat(line, name):
    m = re.search(r"\b" + name + r"=(\d+)(?:\s|$)", line)
    if not m:
        raise ValueError((line, name))
    return int(m[1])

def read(path):
    with path.open() as f:
        reader=csv.DictReader(f)
        result=list(reader)
        assert reader.fieldnames
        return reader.fieldnames,result

def key(row):
    return tuple(int(row[k]) for k in ("family","P","Q","J","Y","k"))

def main(args):
    n=args.n
    out=args.output.resolve()
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        raise ValueError("output directory must be empty")
    out.mkdir(parents=True,exist_ok=True)
    art=BASE/"round-08"
    for s in ("flux_shift","fiber_refine"):
        run(["g++","-O3","-std=c++17",HERE/(s+".cpp"),"-o",out/s],
            out/(s+"-compile.out"),out/(s+"-compile.log"))
    whole=out/"full-from-r8.csv"
    run([sys.executable,art/"large_candidates.py",n,BASE/"round-06/vertical_candidates.csv"],
        whole,out/"full-from-r8.log")
    fields, input_rows=read(whole)
    assert len(input_rows)==len({key(r) for r in input_rows})
    count=Counter()
    input_list=[]
    for r in input_rows:
        fam,p,q,j,y,k=key(r)
        assert p*n*n>=q
        if p*(n-1)**2>=q:
            continue
        count["raw"]+=1
        if fam==1:
            count["horizontal"]+=1
            continue
        if fam==0:
            assert (3*j)%y==0
            if (3*j//y)%2:
                count["odd"]+=1
                continue
        input_list.append(r)
    band=out/"band.csv"
    with band.open("w") as file:
        w=csv.DictWriter(file,fieldnames=fields,lineterminator="\n")
        w.writeheader()
        w.writerows(input_list)
    result=[]
    result.append(f"BAND n={n} raw={count['raw']} horizontal={count['horizontal']} odd={count['odd']} physical_input={len(input_list)}")
    centers=out/"centers.csv"
    shards = min(args.jobs, len(input_list)) if len(input_list)>20 else 1
    if shards==1:
        line=run([out/"flux_shift",band,64,16,"shift"],centers,out/"centers.log")
        _,cres=read(centers)
    else:
        def shard(i):
            source=out/f"band-{i}.csv"
            with source.open("w") as f:
                w=csv.DictWriter(f,fieldnames=fields,lineterminator="\n")
                w.writeheader()
                w.writerows(input_list[i::shards])
            dst=out/f"centers-{i}.csv"
            line=run([out/"flux_shift",source,64,16,"shift"],dst,out/f"centers-{i}.log")
            ff,rr=read(dst)
            assert stat(line,"candidates")==len(input_list[i::shards])
            assert stat(line,"leaves")==len(rr)
            return ff,rr,line
        with ThreadPoolExecutor(max_workers=shards) as pool:
            stages=list(pool.map(shard,range(shards)))
        ff=stages[0][0]
        assert all(s[0]==ff for s in stages)
        cres=[row for _,rows,_ in stages for row in rows]
        with centers.open("w") as f:
            w=csv.DictWriter(f,fieldnames=ff,lineterminator="\n")
            w.writeheader()
            w.writerows(cres)
        labels=("candidates","geoms","tested","no_centers","vertical","shift","point","leaves")
        line="CENTER-AGG shards="+str(shards)+" "+ " ".join(
            k+"="+str(sum(stat(s[2],k) for s in stages)) for k in labels)
        with (out/"centers.log").open("w") as f:
            for s in stages: print(s[2],file=f)
            print(line,file=f)
    result.append(line)
    assert stat(line,"candidates")==len(input_list)
    assert len(cres)==stat(line,"leaves")
    valid={key(r) for r in input_list}
    alive={key(r) for r in cres}
    assert alive<=valid and stat(line,"geoms")==len(alive)
    countkeys=Counter((k[1],k[2],k[5]) for k in map(key,cres))
    keys=list(countkeys)

    def test(g):
        p,q,k=g
        name=f"fiber-{p}-{q}-{k}"
        level=out/(name+".csv")
        line=run([out/"fiber_refine",centers,p,q,k,64,160000],level,out/(name+".log"))
        _, cres=read(level)
        assert stat(line,"input")==countkeys[g]
        assert len(cres)==stat(line,"leaves")+stat(line,"limited")
        lines=[line]
        if cres:
            refined=out/(name+"-refined.csv")
            later=run([out/"fiber_refine",level,p,q,k,256,350000,32],refined,out/(name+"-refined.log"))
            assert stat(later,"input")==len(cres)
            _, cres=read(refined)
            assert len(cres)==stat(later,"leaves")+stat(later,"limited")
            lines.append(later)
        return lines,cres

    unresolved=[]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for ln,bxs in pool.map(test,keys):
            result.extend(ln)
            unresolved.extend(bxs)
    remaining={key(x) for x in unresolved}
    result.append(f"RESULT n={n} center_only={len(valid-alive)} "
                  f"physical={len(alive-remaining)} unresolved_geometries={len(remaining)} "
                  f"unresolved_boxes={len(unresolved)}")
    if unresolved:
        with (out/"unresolved.csv").open("w") as f:
            w=csv.DictWriter(f,fieldnames=list(unresolved[0]),lineterminator="\n")
            w.writeheader()
            w.writerows(unresolved)
    text="\n".join(result)+"\n"
    (out/"verification.txt").write_text(text)
    print(text,end="")
    return int(bool(unresolved))

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("n",type=int)
    p.add_argument("output",type=Path)
    p.add_argument("--jobs",type=int,default=4)
    a=p.parse_args()
    assert 5<=a.n<=40 and 1<=a.jobs<=8
    raise SystemExit(main(a))
