"""Check a matched positive triangle/zero contour against the two exact
pentagon charts. The independent full packing auditor must also be run on both
snapshots. No assertion of a continuous valid interpolation between them.
Usage: python3 audit_flex_contour.py .. pin-growth-step5.json flex-one-fast-exact.json flex-closed-contour.json
"""
from pathlib import Path
import sys,json
args=sys.argv[:]
import audit_all9_transfers as V
U,A,H=V.U,V.A,V.H
def test(old,new,cfile):
 data=[json.loads(Path(p).read_text()) for p in (old,new,cfile)]
 old,new,rows=data;assert len(rows)==1;p=rows[0];assert p['chart']==0 and p['rule']=='line2'
 src={k:A.simple_ccw(V.row(v))for k,v in old['source'].items()};old_s,_,_,_=U.R.R.setup('7101','0030000000')
 for k in 'ADEG':src.setdefault(k,A.simple_ccw(old_s[k]))
 assert len(src)==9
 gaps=V.gaps(A.regular(H.pent,5),list(src.values()));orig=V.row(p['original']);corn=V.row(p['originalCorners']);dst=V.row(p['after']);a,b=V.row(p['support'])
 assert len(orig)==len(dst)==4 and len(corn)==len(set(corn))==3
 assert sum(set(r)==set(corn) for r in gaps)==1
 assert set(corn)<=set(orig) and all(any(A.on(a,b,x)for a,b in A.edges(corn))for x in orig)
 ar=U.area([corn]);assert ar==V.dec(p['originalArea']) and ar>H.ZERO
 assert A.algebraic_area2(orig)in (2*ar,-2*ar)
 assert a!=b and a in dst and b in dst and len(set(dst))==3
 assert all(A.orient(a,b,z)==0 for z in dst)
 assert not A.algebraic_area2(dst) and not V.dec(p['afterArea'])
 final=[A.simple_ccw(V.row(v)) for v in new['source'].values()];assert len(final)==9
 for z in dst:assert any(A.on(v,w,z)for r in final for v,w in A.edges(r))
 print('old exact triangular gap',float(ar),'four tracked boundary points, ending on one line; three distinct endpoints. No new cover claimed.')
if __name__=='__main__':test(*args[2:])
