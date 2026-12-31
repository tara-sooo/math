import sys,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import audit_nine_gap as U
H,N,A,R=U.H,U.N,U.A,U.R.R
def dec(i):return H.K(i[0],tuple(map(tuple,i[1])))
def pt(q):return tuple(map(dec,q))
def main():
 z=json.loads((Path(__file__).resolve().parent/'pin156_exact.json').read_text())
 o,r,k=z['new_move'];m=H.Motion(pt(o),pt(r),k);b=m.inv();f=U.rdata(m);sx,tx,g,gg=R.setup('7101','0030000000')
 v,w=pt(z['pin_source']),pt(z['pin_target']);assert f(v)==w and v in sx['H'] and v in sx['J'] and w in tx['H'] and w in tx['J']
 assert all(m!=H.Motion(*s) for i in sx for s in R.matches(sx[i],tx[i]))
 S=[H.poly(sx[i])for i in 'HJ'];T=[H.poly(tx[i])for i in 'HJ'];X=N.clipall(S,[b.image(p)for p in T])
 assert len(X)==3;pa=U.rings(X);assert len(pa)==len(pa[0])==1
 p=A.simple_ccw(pa[0][0]);q=A.simple_ccw(tuple(f(v)for v in p));assert len(p)==9 and set(p)==set(map(pt,z['piece_source'])) and set(q)==set(map(pt,z['piece_target']))
 assert U.area([p])==dec(z['area'])
 rs=N.erase(S,[b.image(t) for t in T]);rt=N.erase(T,[m.image(s)for s in S])
 s0=[p];t0=[q]
 for i in 'ABCDEFGI':
  r=A.simple_ccw(sx[i]);M=U.rdata(H.Motion(*g[i]));r1=A.simple_ccw(tuple(M(v)for v in r));assert set(r1)==set(tx[i]);s0.append(r);t0.append(r1)
 assert len(s0)==len(t0)==9
 A.covers(A.regular(H.pent,5),s0+rs);A.covers(A.regular(H.D,12),t0+rt)
 x,y=U.rings(rs),U.rings(rt);assert U.area(rs)==U.area(rt)==3*H.ONE-U.area(s0)==3*H.ONE-U.area(t0)
 print('9-colored partial verified; exact core',float(U.area([p])),'remaining',float(U.area(rs)),'residual polygons',U.dump_rings(x),U.dump_rings(y),flush=True)
if __name__=='__main__':main()
