"""Non-overlapping logical regular-file sizes; no symlink traversal."""
import collections, pathlib, sys, json
root=pathlib.Path(sys.argv[1])
out=collections.Counter()
formats=collections.Counter()
for f in root.rglob("*"):
    if f.is_symlink() or not f.is_file():
        continue
    rel=f.relative_to(root).parts
    n=f.stat().st_size
    if rel[0]==".elan":
        group="Lean/toolchain" if "toolchains" in rel else "Elan/other"
        kind="source" if f.suffix in (".lean",".c",".h",".cpp") else "binary/other"
    elif rel[:2]==(".lake","build"):
        group="first-party"
        kind="generated"
    elif rel[:2]==(".lake","packages") and len(rel)>2:
        group=rel[2]
        rest=rel[3:]
        kind="generated" if ".lake" in rest else "git" if ".git" in rest else "source" if f.suffix in (".lean",".c",".cpp",".h") else "other"
    else:
        group="other"
        kind="other"
    out[(group,kind)]+=n
    formats[(group,f.suffix or "(none)")]+=n
for (group,kind),size in sorted(out.items()):
    print("FAST_CI_BYTES",group,kind,size)
for (group,ext),size in sorted(formats.items()):
    if size>=1000000:
        print("FAST_CI_FORMAT_BYTES",group,ext,size)
print("FAST_CI_TOTAL_BYTES",sum(out.values()))
