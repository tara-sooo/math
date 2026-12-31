"""An alternative 7201/E partial state prioritizing a single gap in EACH parent.
One rational C motion plus a triangle growing A; still not a nine-piece dissection.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
saved=sys.argv[:]
import new_C_7201_proof as Z
U,H,A,N=Z.U,Z.H,Z.A,Z.N
def splice(r,x,y,z):
 r=A.simple_ccw(r);hit=[i for i,(a,b) in enumerate(A.edges(r)) if A.on(a,b,x) and A.on(a,b,y)]
 assert len(hit)==1 and not any(v in (x,y) for v in r)
 i=hit[0];a,b=r[i],r[(i+1)%len(r)];d=A.diff(b,a)
 if A.dot(A.diff(y,x),d).sign()<0:x,y=y,x
 result=r[:i+1]+(x,z,y)+r[i+1:]
 out=A.simple_ccw(result)
 assert A.algebraic_area2(result)>H.ZERO
 return U.clean(out)
def main():
 s0,t0,G,X,rs,rt=N.initial()
 for w in [(0,'C','free',(None,None)),(1,'C','any',(5798255,-4896794)),(0,'C','free',(21521409,538003))]:X,rs,rt=N.apply(G,X,rs,rt,*w)
 S,=U.rings(X['C']+rs);D,=U.rings([G['C'].image(p)for p in X['C']]+rt);p,=S;q,=D
 h=-85*H.ONE/141;T=H.Motion((419*H.ONE/287,203*H.ONE/222),((1-h*h)/(1+h*h),2*h/(1+h*h)),1)
 f=U.rdata(T);g=U.rdata(T.inv());mq=tuple(f(z)for z in q)
 lp,lq=Z.split(p,mq);ys=Z.loops([e for e in lp if Z.inner(mq,Z.mid(e))]+[e for e in lq if Z.inner(p,Z.mid(e))])
 assert len(ys)==1;nc=U.clean(A.simple_ccw(ys[0]))
 sp,=Z.residual(lp,ys[0]);dp,=Z.residual(lq,ys[0]);sp=U.clean(A.simple_ccw(sp));dp=U.clean(A.simple_ccw(tuple(g(z)for z in dp)))
 assert U.area([sp])==U.area([dp])
 G['C']=T.inv();st={k:U.clean(A.simple_ccw(U.rings(ps)[0][0])) if k!='C' else nc for k,ps in X.items()}
 dst={k:A.simple_ccw(tuple(U.rdata(G[k])(v)for v in r)) for k,r in st.items()}
 P,Q=A.regular(H.pent,5),A.regular(H.D,12)
 A.covers(P,list(st.values())+[sp]);A.covers(Q,list(dst.values())+[dp])
 av=X['A'][0];a,b=av[1],av[2];v=A.diff(b,a);x=Z.at(a,v,H.ONE/50);y=Z.at(a,v,49*H.ONE/50);c=Z.at(Z.mid((a,b)),(v[1],-v[0]),3*H.ONE/10)
 mapA=U.rdata(G['A']);ta=U.area([A.simple_ccw((x,y,c))]);assert 746*H.ONE<10**6*ta<747*H.ONE
 old=U.area([sp]);nsp=splice(sp,x,y,c);ndp=splice(dp,mapA(x),mapA(y),mapA(c));Anew=splice(st['A'],x,y,c)
 assert U.area([nsp])==U.area([ndp])==old-ta and U.area([Anew])==U.area([st['A']])+ta
 st['A']=Anew;dst['A']=A.simple_ccw(tuple(mapA(v)for v in Anew))
 A.covers(P,list(st.values())+[nsp]);A.covers(Q,list(dst.values())+[ndp])
 assert len(st)==len(dst)==9 and all(U.area([st[k]])==U.area([dst[k]]) for k in st)
 assert 122*H.ONE<1000*U.area([nsp])<124*H.ONE
 print('exact C-only state: one gap each, area',float(old),'C sides',len(nc))
 print('A expansion exact',float(ta),'result: nine Jordan pieces and one gap on each side; area', float(U.area([nsp])),'gap side counts',len(nsp),len(ndp),'piece side counts',[len(st[k])for k in sorted(st)],flush=True)
 global ATRI
 ATRI=[(x,y,c),tuple(mapA(w)for w in (x,y,c))]
 return st,dst,[nsp],[ndp],G
def draw(bundle,path):
 st,dt,sg,tg,G=bundle;colors={'A':'#cf8973','B':'#83abc0','C':'#e4ac40','D':'#6a9791','F':'#88af89','G':'#c887a3','H':'#d8c5b2','I':'#9897bd','J':'#8cafc3'}
 out=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 940 455"><defs><pattern id="gap" width="6" height="6" patternUnits="userSpaceOnUse" patternTransform="rotate(38)"><rect width="6" height="6" fill="#fbe0e3"/><path d="M0 0V6" stroke="#ab3354" stroke-width="2"/></pattern></defs><rect width="940" height="455" fill="#fffcf8"/><g font-family="DejaVu Sans,sans-serif" fill="#24323d"><text x="25" y="36" font-size="23" font-weight="700">A new C and an extension of A, keeping one gap on each side</text><text x="25" y="63" font-size="14">Each color is a single congruent Jordan polygon. Each hatched region is also a single polygon.</text></g>']
 for i,(P,ps,holes)in enumerate(((H.pent,st,sg),(H.D,dt,tg))):
  xx=[float(x)for x,y in P];yy=[float(y)for x,y in P];cx=(max(xx)+min(xx))/2;cy=(max(yy)+min(yy))/2
  def form(p):return ' '.join(f'{228+467*i+145*(float(x)-cx):.4f},{237-145*(float(y)-cy):.4f}'for x,y in p)
  for k,q in ps.items():out.append(f'<polygon points="{form(q)}" fill="{colors[k]}" stroke="#42505a" stroke-width="1.0" stroke-linejoin="round"/>')
  for p in holes:out.append(f'<polygon points="{form(p)}" fill="url(#gap)" stroke="#a62f4d" stroke-width="1.15" stroke-linejoin="round"/>')
  out.append(f'<polygon points="{form(ATRI[i])}" fill="#167873" stroke="#005a58" stroke-width="1.4" stroke-linejoin="round"/><polygon points="{form(P)}" fill="none" stroke="#24343c" stroke-width="1.7"/>')
 out.append('<g font-family="DejaVu Sans,sans-serif" font-size="14" fill="#26333c"><rect x="26" y="399" width="18" height="15" fill="#e4ac40"/><text x="53" y="412">New 8-sided C</text><rect x="191" y="399" width="18" height="15" fill="#167873"/><text x="216" y="412">Triangle added to A</text><rect x="387" y="399" width="18" height="15" fill="url(#gap)"/><text x="415" y="412">One gap: 10 sides left, 17 right. Equal unfilled area: 0.122963615081.</text><text x="26" y="437">Nine whole pieces, but not a complete dissection.</text></g></svg>')
 Path(path).write_text('\n'.join(out)+'\n')
if __name__=='__main__':
 v=main()
 if '--svg' in saved:draw(v,saved[saved.index('--svg')+1])
