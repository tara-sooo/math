"""Fetch exactly manifest-pinned package trees without full git histories."""
import concurrent.futures, json, pathlib, re, subprocess, time
root=pathlib.Path(".lake/packages")
root.mkdir(parents=True,exist_ok=True)
packages=json.loads(pathlib.Path("lake-manifest.json").read_text())["packages"]
def fetch(p):
    name=p["name"].strip("«»")
    assert re.fullmatch(r"[A-Za-z0-9_-]+",name)
    assert p["type"]=="git" and re.fullmatch(r"https://github.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+",p["url"])
    rev=p["rev"]
    assert re.fullmatch("[0-9a-f]{40}",rev)
    d=root/name
    start=time.monotonic()
    d.mkdir()
    def run(*cmd):
        subprocess.run(["git","-C",str(d),*cmd],check=True)
    run("init","-q")
    run("remote","add","origin",p["url"])
    run("fetch","--quiet","--depth=1","--no-tags","origin",rev)
    run("checkout","--quiet","--detach",rev)
    assert subprocess.check_output(["git","-C",str(d),"rev-parse","HEAD"],text=True).strip()==rev
    print("FAST_CI_SHALLOW",name,rev,round(time.monotonic()-start,3),flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
    list(pool.map(fetch,packages))
