#!/usr/bin/env python3
"""Acquire all 28 Oka reports, including both editions of reports 27/28.

Python standard library only. Never execute or extract the downloaded files.
Record IDs are the explicit versioned DOIs in report 28 v2's Zenodo description.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

V1 = (24715058,24716402,24717435,24718206,24718633,24719516,
      24720083,24721179,24721826,24722354,24722840,24744741,
      24745306,24745513,24745679,24745840,24746072,24746347,
      24746679,24747056,24747418,24747787,24749989,24751423,
      24753175,24753731,24754201,24754411)
RECORDS = [(n,1,rid) for n,rid in enumerate(V1,1)] + [(27,2,24825873),(28,2,24826794)]
SOURCE = "https://zenodo.org/records/24826794"
MANIFEST = "manifest.json"

def atomic_json(path, obj):
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(json.dumps(obj, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    os.replace(tmp, path)

def retry(operation):
    for i in range(4):
        try:
            return operation()
        except (OSError, ValueError) as exc:
            if isinstance(exc, urllib.error.HTTPError) and exc.code not in (408,429,500,502,503,504):
                raise
            if i == 3:
                raise
            delay = 2**i
            if isinstance(exc, urllib.error.HTTPError):
                try: delay = max(delay, min(60, int(exc.headers.get("Retry-After","0"))))
                except ValueError: pass
            time.sleep(delay)

def request(url):
    return urllib.request.urlopen(urllib.request.Request(url,headers={"User-Agent":"Oka-series-independent-audit/1.0"}),timeout=45)

def get_metadata(rid):
    def get():
        with request(f"https://zenodo.org/api/records/{rid}") as response:
            return json.load(response)
    doc = retry(get)
    if int(doc["id"]) != rid or doc["metadata"]["doi"] != f"10.5281/zenodo.{rid}":
        raise ValueError(f"Record identity mismatch: {rid}")
    if not doc.get("files"):
        raise ValueError(f"No file list: {rid}")
    return doc

def hashes(path, algorithm):
    h = hashlib.new(algorithm)
    sha = hashlib.sha256()
    size = 0
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024*1024), b""):
            h.update(chunk); sha.update(chunk); size += len(chunk)
    return size, h.hexdigest(), sha.hexdigest()

def validate_file(path, item):
    algorithm, expected = item["checksum"].split(":",1)
    size, digest, sha = hashes(path, algorithm)
    if size != item["size"] or digest.lower() != expected.lower():
        raise ValueError(f"Checksum or size mismatch: {path}")
    return sha

def safe_name(name):
    if not name or name in (".","..","record.json") or "/" in name or "\\" in name or "\x00" in name or name.endswith(".part"):
        raise ValueError(f"Unsafe or reserved Zenodo file name: {name!r}")
    return name

def download_one(rid, entry, folder, root):
    name = safe_name(entry["key"])
    dest = folder / name
    item = {"name": name, "path": dest.relative_to(root).as_posix(),
            "size": int(entry["size"]), "checksum": entry["checksum"],
            "url": f"https://zenodo.org/records/{rid}/files/" + urllib.parse.quote(name,safe="") + "?download=1"}
    try:
        if dest.is_file():
            item["sha256"] = validate_file(dest,item)
            return item
    except ValueError:
        pass
    part = dest.with_name(dest.name + ".part")
    def transfer():
        try:
            with request(item["url"]) as src, part.open("wb") as out:
                for chunk in iter(lambda: src.read(1024*1024),b""):
                    out.write(chunk)
            sha = validate_file(part,item)
            os.replace(part,dest)
            return sha
        finally:
            if part.exists(): part.unlink()
    item["sha256"] = retry(transfer)
    return item

def process(root, record):
    n,v,rid = record
    doc = get_metadata(rid)
    m = doc["metadata"]
    folder = root / f"report-{n:02d}-v{v}-{rid}"
    folder.mkdir(parents=True,exist_ok=True)
    atomic_json(folder/"record.json",doc)
    files = [download_one(rid,e,folder,root) for e in doc["files"]]
    license_ = m.get("license")
    return {"report":n,"edition":v,"record_id":rid,"doi":m["doi"],
            "title":m["title"],"version":m.get("version"),"license":license_,
            "publication_date":m.get("publication_date"),"modified":doc.get("modified"),
            "creators":m.get("creators",[]),
            "metadata_path":(folder/"record.json").relative_to(root).as_posix(),"files":files}

def check_complete(manifest):
    expected = set(RECORDS)
    actual = [(r["report"],r["edition"],r["record_id"]) for r in manifest["records"]]
    if set(actual) != expected or len(actual) != len(expected) or manifest.get("errors"):
        raise ValueError("Incomplete corpus; rerun downloader")
    if len({f["path"] for r in manifest["records"] for f in r["files"]}) != sum(len(r["files"]) for r in manifest["records"]):
        raise ValueError("Duplicate file paths")

def verify(root, manifest):
    check_complete(manifest)
    for record in manifest["records"]:
        folder = root / f"report-{record['report']:02d}-v{record['edition']}-{record['record_id']}"
        metadata_path = folder/"record.json"
        if record["metadata_path"] != metadata_path.relative_to(root).as_posix():
            raise ValueError("Unexpected metadata path")
        doc = json.loads(metadata_path.read_text(encoding="utf-8"))
        if int(doc["id"]) != record["record_id"] or doc["metadata"]["doi"] != record["doi"]:
            raise ValueError("Local metadata identity mismatch")
        expected = sorted((f["key"],int(f["size"]),f["checksum"]) for f in doc["files"])
        actual = sorted((f["name"],f["size"],f["checksum"]) for f in record["files"])
        if expected != actual:
            raise ValueError(f"Manifest omits or alters metadata-listed files: {record['record_id']}")
        for item in record["files"]:
            path = folder/safe_name(item["name"])
            if item["path"] != path.relative_to(root).as_posix():
                raise ValueError("Unexpected file path")
            if validate_file(path,item) != item["sha256"]:
                raise ValueError(f"SHA-256 mismatch: {path}")
    return summarize(manifest)

def summarize(manifest):
    files = [f for r in manifest["records"] for f in r["files"]]
    return {"records":len(manifest["records"]),"reports":len({r["report"] for r in manifest["records"]}),
            "files":len(files),"pdfs":sum(f["name"].rstrip("\u2060\u200b\ufeff").lower().endswith(".pdf") for f in files),
            "zips":sum(f["name"].rstrip("\u2060\u200b\ufeff").lower().endswith(".zip") for f in files),
            "bytes":sum(f["size"] for f in files),"errors":manifest.get("errors",[])}

def verify_pin(manifest, pin_path):
    pinned = json.loads(pin_path.read_text(encoding="utf-8"))
    check_complete(pinned)
    def identity(doc):
        return {(r["report"],r["edition"],r["record_id"],r["doi"],f["name"]):
                (f["size"],f["checksum"],f["sha256"]) for r in doc["records"] for f in r["files"]}
    if identity(manifest) != identity(pinned):
        raise ValueError("Corpus differs from the pinned published file inventory or hashes")
    return True

def make_bundle(root, manifest, target):
    if target.resolve().is_relative_to(root.resolve()):
        raise ValueError("Bundle must be outside the corpus directory")
    target.parent.mkdir(parents=True,exist_ok=True)
    part = target.with_name(target.name+".part")
    with zipfile.ZipFile(part,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        z.write(root/MANIFEST,MANIFEST)
        for r in manifest["records"]:
            z.write(root/r["metadata_path"],r["metadata_path"])
            for f in r["files"]:z.write(root/f["path"],f["path"])
    os.replace(part,target)

def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path,default=Path("oka-zenodo-corpus"))
    p.add_argument("--workers",type=int,default=3,choices=range(1,5))
    p.add_argument("--verify-only",action="store_true")
    p.add_argument("--expected-manifest",type=Path,help="Pinned corpus manifest; defaults to corpus-manifest.json beside this script if present")
    p.add_argument("--bundle",type=Path,help="Optional single ZIP of the verified corpus (outside --output)")
    args = p.parse_args(argv)
    root = args.output
    if args.verify_only:
        manifest = json.loads((root/MANIFEST).read_text(encoding="utf-8"))
    else:
        root.mkdir(parents=True,exist_ok=True)
        manifest = {"source":SOURCE,"schema_version":1,"records":[],"errors":[]}
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            jobs = {pool.submit(process,root,r):r for r in RECORDS}
            for job in as_completed(jobs):
                n,v,rid = jobs[job]
                try:
                    r = job.result()
                    manifest["records"].append(r)
                    print(f"OK {n:02d} v{v} ({rid}): {len(r['files'])} files",file=sys.stderr)
                except Exception as exc:
                    manifest["errors"].append({"report":n,"edition":v,"record_id":rid,"error":str(exc)})
                    print(f"ERROR {n:02d} v{v}: {exc}",file=sys.stderr)
        manifest["records"].sort(key=lambda r:(r["report"],r["edition"]))
        manifest["errors"].sort(key=lambda r:(r["report"],r["edition"]))
        atomic_json(root/MANIFEST,manifest)
    try:
        summary = verify(root,manifest)
        pin = args.expected_manifest
        if pin is None:
            adjacent = Path(__file__).resolve().with_name("corpus-manifest.json") if "__file__" in globals() else None
            if adjacent is not None and adjacent.is_file(): pin = adjacent
        summary["pinned_manifest_verified"] = verify_pin(manifest,pin) if pin is not None else False
        if args.bundle:make_bundle(root,manifest,args.bundle)
    except Exception as exc:
        print(json.dumps(summarize(manifest),ensure_ascii=False),file=sys.stdout)
        print(str(exc),file=sys.stderr)
        return 1
    print(json.dumps(summary,ensure_ascii=False))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
