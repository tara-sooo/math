"""Exact convex augmenting patches in the unassigned old H region of 7101.
This verifies partial source/target matchings; it does not claim a nine-piece
dissection.  Run with python3 check_positive_patches.py [--svg output.svg].
"""
from pathlib import Path
import sys, argparse
root = Path(__file__).resolve().parent.parent
if not (root/'orbit/poses.py').exists(): root=Path(__file__).resolve().parent/'base'
sys.path.insert(0,str(root/'orbit'))
from poses import instances, ccw, det, add, sub, times, dot, clip, edges, twice, K, ZERO, ONE, pent, D
from collections import defaultdict
from dataclasses import dataclass

def poly(p):
    if len(p)<3 or not twice(p):return ()
    p=list(ccw(tuple(p)))
    for _ in range(len(p)):
        v=next((j for j,x in enumerate(p) if x==p[j-1] or not det(sub(x,p[j-1]),sub(p[(j+1)%len(p)],x))),None)
        if v is None:break
        del p[v]
        if len(p)<3:return ()
    assert all(det(sub(y,x),sub(z,y))>0 for x,y,z in zip(p,p[1:]+p[:1],p[2:]+p[:2]))
    return tuple(p)
def inter(a,b):return poly(clip(a,b)) if a and b else ()
def half(a,u,v):
    o=[];e=sub(v,u)
    for x,y in edges(a):
        k,l=det(e,sub(x,u)),det(e,sub(y,u))
        if k.sign()>=0:o.append(x)
        if k.sign()*l.sign()<0:o.append(add(x,times(k/(k-l),sub(y,x))))
    return poly(tuple(o))
def diff(a,b):
    if not inter(a,b):return [a]
    out=[]
    for u,v in edges(b):
        q=half(a,v,u)
        if q:out.append(q)
        a=half(a,u,v)
        if not a:break
    return out
def remove(ps,cut):
    return [q for p in ps for q in diff(p,cut)]
def area(ps):return sum((twice(p)/2 for p in ps),ZERO)
def disjoint(ps):
    for i,a in enumerate(ps):
        for b in ps[:i]:
            assert not inter(a,b),'positive interior overlap'
def together(a,ps):
    holes=[a]
    for j in ps:holes=remove(holes,j)
    return not holes

@dataclass(frozen=True)
class Motion:
    v:tuple=(ZERO,ZERO)
    u:tuple=(ONE,ZERO)
    f:int=1
    def lin(self,p):
        a,b=self.u;x,y=p
        return a*x-self.f*b*y,b*x+self.f*a*y
    def apply(self,p):return add(self.v,self.lin(p))
    def image(self,q):return poly(tuple(self.apply(z) for z in q))
    def compose(self,q):return Motion(self.apply(q.v),self.lin(q.u),self.f*q.f)
    def inv(self):
        a,b=self.u
        h=Motion((ZERO,ZERO),(a,-self.f*b),self.f)
        return Motion(h.lin(times(-ONE,self.v)),h.u,h.f)

def main(svg=None):
    name='7101';selector='0030000000';word1=('J','B','J','I','J','B','C');word2=('J','B','C')
    tag,aa,bb,mm=next(v for v in instances() if v[0]==name)
    labels='ABCDEFGHIJ'
    S={i:poly(p) for i,p in zip(labels,aa)}
    T={i:poly(p) for i,p in zip(labels,bb)}
    L='BCFIJ'
    G={i:Motion(*mm[k][int(selector[k])]) for k,i in enumerate(labels)}
    for i in labels:
        m=G[i]
        assert dot(m.u,m.u)==ONE and m.f in (-1,1)
        assert set(m.image(S[i]))==set(T[i])
    X={i:[S[i]] for i in L};rs=[S['H']];rt=[T['H']]
    def imgs(i):return [G[i].image(p) for p in X[i]]
    orig=area(rs)
    def faces():
        a=[p for ps in X.values() for p in ps]+rs+[S[i] for i in 'ADEG']
        b=[p for i in L for p in imgs(i)]+rt+[T[i] for i in 'ADEG']
        for pp,parent in [(a,poly(pent)),(b,poly(D))]:
            disjoint(pp)
            assert all(together(p,[parent]) for p in pp)
            assert area(pp)==twice(parent)/2==3*ONE
    faces()
    for k,w,x0,y0,expected in [(1,word1,14998895,-12259320,(5341,5342)),(2,word2,14610407,-11162200,(2339,2340))]:
        # The rational probe identifies the same convex fragment, but is not used
        # to establish support or area.  Intersect the exact updated source cells.
        probe=(ONE*x0/10**7,ONE*y0/10**7)
        def inside(q):return all(det(sub(v,u),sub(probe,u)).sign()>=0 for u,v in edges(q))
        pre=Motion();hist=[];cand=rs[:]
        for j,i in enumerate(w[::2]):
            old=w[2*j-1] if j else 'H';f=G[i].compose(pre);back=f.inv()
            hist.append((old,i,pre))
            targets=imgs(w[2*j+1]) if 2*j+1<len(w) else rt
            cand=[z for q in cand for t in targets if (z:=inter(q,back.image(t)))]
            if 2*j+1<len(w):pre=G[w[2*j+1]].inv().compose(f)
        # A convex subtraction implementation can internally split the same
        # geometrical candidate along an irrelevant extension of a clipping line.
        # All positive fragments of this word are disjoint. If there is more than
        # one component, retain only the polygonal component containing the probe.
        assert cand
        inds={j for j,p in enumerate(cand) if inside(p)}
        def adjacent(p,q):
            return any(not det(sub(b,a),sub(c,a)) and not det(sub(b,a),sub(d,a)) and
                       max(min(dot(sub(b,a),sub(c,a)),dot(sub(b,a),sub(d,a))),ZERO) <
                       min(max(dot(sub(b,a),sub(c,a)),dot(sub(b,a),sub(d,a))),dot(sub(b,a),sub(b,a)))
                       for a,b in edges(p) for c,d in edges(q))
        for _ in range(len(cand)):
            ns=inds|{j for j,p in enumerate(cand) if any(adjacent(p,cand[h]) for h in inds)}
            if ns==inds:break
            inds=ns
        assert inds
        patch=[p for j,p in enumerate(cand) if j in inds];disjoint(patch)
        gain=area(patch)
        assert expected[0]*orig < 10000*gain < expected[1]*orig
        delete=defaultdict(list); claim=defaultdict(list)
        for old,new,m in hist:
            for z in patch:
                p=m.image(z);delete[old].append(p);claim[new].append(p)
        # No source material is used twice, including when label B is revisited.
        for old,ps in delete.items():
            disjoint(ps)
            assert all(together(p,rs if old=='H' else X[old]) for p in ps)
        for i in L:
            for p in delete[i]:X[i]=remove(X[i],p)
            X[i]+=claim[i]
        for p in patch:
            rs=remove(rs,p);rt=remove(rt,f.image(p))
        assert area(rs)==area(rt)
        faces()
        print('augmentation',k,'word',w,'gain',round(float(gain),12),'fraction of initial H',round(float(gain/orig),12))
    used=(orig-area(rs))/orig
    assert 7680*ONE<10000*used<7681*ONE
    assert area(rs)>0
    def components(ps):
        remaining=set(range(len(ps)));n=0
        while remaining:
            n+=1;q=[remaining.pop()]
            while q:
                a=q.pop()
                ns={j for j in remaining if adjacent(ps[a],ps[j])}
                q.extend(ns);remaining-=ns
        return n
    cs={i:components(X[i]) for i in L}
    assert all(components(imgs(i))==cs[i] for i in L)
    assert any(n>1 for n in cs.values())
    print('connected components of piece interiors',cs)
    print('two augmentations: 0.7680 < assigned fraction of H < 0.7681')
    print('remaining H area in either assembly',round(float(area(rs)),12),'; NOT a complete dissection')
    if svg:
        import html
        out=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 870 505"><rect width="870" height="505" fill="#fcfaf5"/>',
             '<g font-family="DejaVu Sans,sans-serif" fill="#1f2e39"><text x="32" y="39" font-size="23" font-weight="700">Partial transport of the omitted cell H</text>',
             '<text x="32" y="69" font-size="15">Layout 7101 / 003. Five motions carry 76.80% of H. This is not a nine-piece dissection.</text></g>']
        colors={'A':'#dbdfe1','D':'#dbdfe1','E':'#dbdfe1','G':'#dbdfe1','B':'#65a2bd','C':'#e5b65e','F':'#958dc5','I':'#6fa98f','J':'#d58b77','H':'#d0395e'}
        for side,(xs,rr,old,parent) in enumerate([(X,rs,S,poly(pent)),({i:imgs(i) for i in L},rt,T,poly(D))]):
            cx=(min(float(x) for x,y in parent)+max(float(x) for x,y in parent))/2
            cy=(min(float(y) for x,y in parent)+max(float(y) for x,y in parent))/2
            def points(p):return ' '.join(f'{222+425*side+(float(x)-cx)*149:.4f},{267-(float(y)-cy)*149:.4f}' for x,y in p)
            def plot(p,color,stroke,w,dash=''):
                out.append(f'<polygon points="{points(p)}" fill="{color}" stroke="{stroke}" stroke-width="{w}" stroke-linejoin="round" {dash}/>')
            for i in 'ADEG':plot(old[i],colors[i],'white',1)
            for i in L:
                for p in xs[i]:plot(p,colors[i],colors[i],.25)
            for p in rr:plot(p,colors['H'],colors['H'],.25)
            plot(old['H'],'none','#4a3642',1.3,'stroke-dasharray="4 3"')
            plot(parent,'none','#263946',2)
        out.append('<g font-family="DejaVu Sans,sans-serif" font-size="14" fill="#263946">')
        for k,i in enumerate(['B','C','F','I','J','H','A']):
            x=56+77*k
            out.append(f'<rect x="{x}" y="451" width="15" height="15" rx="2" fill="{colors[i]}"/><text x="{x+21}" y="464">'+('free' if i=='H' else ('fixed' if i=='A' else i))+'</text>')
        out.append('<path d="M626 459h29" stroke="#4a3642" stroke-width="1.5" stroke-dasharray="4 3"/><text x="664" y="464">original H</text></g></svg>')
        Path(svg).write_text('\n'.join(out)+'\n')
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--svg');main(ap.parse_args().svg)

