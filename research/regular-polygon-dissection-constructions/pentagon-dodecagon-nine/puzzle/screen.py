"""Reproduce the two floating-point screens. No third-party dependencies."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess,sys,tempfile,os
BASE=Path(__file__).resolve().parent
jobs=int(sys.argv[1]) if sys.argv[1:] else 1
assert 1<=jobs<=64

def generate(name,*args):
    v=subprocess.run([sys.executable,str(BASE/name),*args],stdout=subprocess.PIPE,
                     stderr=subprocess.PIPE,text=True)
    if v.returncode:
        sys.stderr.write(v.stderr)
        v.check_returncode()
    return v.stdout

def cases(data):
    src=iter(data.splitlines(keepends=True))
    for line in src:
        n=int(line.split()[-1])
        yield n,line+''.join(next(src) for _ in range(n+2))

def run(record):
    n,txt=record
    v=subprocess.run([str(exe)],input=txt,text=True,capture_output=True,check=True)
    if v.stdout:print(txt.splitlines()[0],v.stdout,flush=True)
    result=[]
    for line in v.stderr.splitlines():
        s=line.split()
        nodes,leaves,stuck,wins=map(int,s[5:12:2])
        if not leaves or stuck:print('review',line,flush=True)
        result.append((nodes,leaves,stuck,wins))
    assert len(result)==2
    return tuple(map(sum,zip(*result)))

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'tile'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',str(BASE/'tile.cpp'),'-o',str(exe)],check=True)
        sample=Path(tmp)/'shapes'
        sample.write_text(generate('data.py'))
        for name,data in [('phases',generate('more.py','12')),('splits',generate('extra.py',str(sample)))]:
            batch=list(cases(data))
            print(name,Counter(n for n,t in batch),flush=True)
            with ThreadPoolExecutor(max_workers=jobs) as pool:
                results=list(pool.map(run,batch))
            print(name,'nodes leaves stuck hits',*(sum(v) for v in zip(*results)),flush=True)

