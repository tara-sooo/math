"""Exact source-state manifest for successful branch-local build products."""
import hashlib,json,os,pathlib,subprocess,sys
BASE="3ddf1c523f5dfb93fac3f038b72909775ff32b9e"
def sources():
    paths=[pathlib.Path("CurvedDudeney.lean"),*pathlib.Path("CurvedDudeney").rglob("*.lean")]
    return {p.as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(paths) if p.is_file()}
def read(path):
    data=json.loads(pathlib.Path(path).read_text())
    assert data["base"]==BASE
    assert data["ref"]==os.environ["GITHUB_REF"]
    subprocess.run(["git","merge-base","--is-ancestor",data["sha"],"HEAD"],check=True)
    for p,h in data["sources"].items():
        path=pathlib.PurePosixPath(p)
        assert p=="CurvedDudeney.lean" or (path.parts[0]=="CurvedDudeney" and ".." not in path.parts and path.suffix==".lean")
        assert len(h)==64 and all(c in "0123456789abcdef" for c in h)
    return data
if __name__=="__main__":
    mode,path=sys.argv[1:]
    if mode=="validate":
        read(path)
    elif mode=="write":
        pathlib.Path(path).write_text(json.dumps(dict(base=BASE,ref=os.environ["GITHUB_REF"],sha=os.environ["GITHUB_SHA"],sources=sources()),sort_keys=True))
    else:
        raise SystemExit("bad source-state mode")
