"""Verify length-cut witnesses and reject residual records by exact containment.
Uses SymPy (exact rational linear algebra and polynomial reduction), no floats.
Run after checker logs are generated, from their directory.
"""
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q
import sympy as S
from layouts import layouts, encode
A=S.Symbol('a'); H=A**2
ZERO=S.Integer(0)

def red(x):
    return S.rem(S.Poly(S.expand(x),A,domain='QQ'),S.Poly(A**4-3,A,domain='QQ')).as_expr()

def sign(x):
    x=red(x)
    if x==0:return 0
    coeff=[Q(S.Poly(x,A).nth(i)) for i in range(4)]
    lo,hi=Q(1316,1000),Q(1317,1000)
    assert lo**4<3<hi**4
    for _ in range(100):
        lb=sum(c*(lo if c>=0 else hi)**i for i,c in enumerate(coeff))
        ub=sum(c*(hi if c>=0 else lo)**i for i,c in enumerate(coeff))
        if lb>0:return 1
        if ub<0:return -1
        mid=(lo+hi)/2
        if mid**4<3:lo=mid
        else:hi=mid
    raise AssertionError(('unresolved exact sign',x))

def cutcheck(vs,parts):
    U,b,inc=map(int,parts[:3]);p=list(map(int,parts[3:]));assert len(p)==12
    assert all(p[p[i]]==i and p[i]!=i for i in range(12))
    arcs=[]
    for i,j in enumerate(p):
        if i<j:
            u,v=2*vs[i][3],2*vs[j][3];arcs.extend(((u,v+1),(v,u+1)))
    bit=lambda i:(U>>i)&1
    assert not any(bit(u) and not bit(v) for u,v in arcs)
    assert inc==sum(not bit(u) and bit(v) for u,v in arcs)
    P=sum(bit(2*i)-bit(2*i+1) for i in range(3))
    Q_=sum(bit(2*i)-bit(2*i+1) for i in range(3,7))
    assert b==8*P+5*Q_
    assert sign(2*P+A*Q_)>0 or (sign(2*P+A*Q_)==0 and inc>0)

def setup(records,slots,mask,p):
    ts,ss=encode(records); vs=ts+ss
    vmap=[]; loc={}; term={}; terminals=[]; first=[]; k=0
    for i,(pos,d,ang,row) in enumerate(vs):
        first.append(k);vmap.extend([i]*d);k+=d
    for j,(pos,d,ang,row) in enumerate(vs):
        f=first[j]
        for i in range(d-1):loc[2*(f+i)+1]=2*(f+i+1);loc[2*(f+i+1)]=2*(f+i)+1
        nxt=(j+1)%6+6*(j//6);x,y=2*(f+d-1)+1,2*first[nxt];term[x]=term[y]=j;terminals.append((x,y))
    link={};inv={}
    assert sorted(slots)==list(range(10,20))
    for i,j in enumerate(slots):
        inv[j]=i
        for b in range(2):x,y=2*i+b,2*j+(b^((mask>>i)&1));link[x]=y;link[y]=x
    rayterm={}
    for j,(x,y) in enumerate(terminals):
        for f in (x,y):
            for n in range(1,21):
                f=link[f]
                if f in term:
                    assert term[f]==p[j]
                    break
                for g in (f,loc[f]):
                    if g in rayterm:assert rayterm[g] in (j,p[j])
                    rayterm[g]=j
                f=loc[f]
            else:raise AssertionError('not a path')
    return vs,vmap,first,inv,rayterm

def solve(records,slots,mask,p):
    vs,vmap,first,inv,rayterm=setup(records,slots,mask,p)
    M=S.zeros(12,10)
    for i,j in enumerate(slots):M[vmap[i],i]=M[vmap[j],i]=1
    al=next(iter(S.linsolve((M,S.Matrix([x[2] for x in vs])))))
    pairs=[(i,j) for i,j in enumerate(p) if i<j];assert len(pairs)==6
    M=S.zeros(7,6)
    for k,(i,j) in enumerate(pairs):M[vs[i][3],k]+=1;M[vs[j][3],k]+=1
    z=next(iter(S.linsolve((M,S.Matrix([2]*3+[A]*4))))); L=[z[next(k for k,pair in enumerate(pairs) if i in pair)] for i in range(12)]
    return vs,first,inv,rayterm,al,L

# Unit directions in 30-degree steps; exact h=sqrt(3)=a^2.
D=[(1,0),(H/2,S.Rational(1,2)),(S.Rational(1,2),H/2),(0,1),(-S.Rational(1,2),H/2),(-H/2,S.Rational(1,2)),(-1,0),(-H/2,-S.Rational(1,2)),(-S.Rational(1,2),-H/2),(0,-1),(S.Rational(1,2),-H/2),(H/2,-S.Rational(1,2))]
# CCW exterior side directions of normalized T and S.
DROWS=[0,4,8,0,3,6,9]

def constraints(records,slots,mask,p):
    vs,first,inv,rayterm,al,L=solve(records,slots,mask,p)
    pos=[(ZERO,ZERO)]*12
    for j in range(12):
        if j in (0,6):continue
        x,y=pos[j-1];u,v=D[DROWS[vs[j-1][3]]];pos[j]=(x+L[j-1]*u,y+L[j-1]*v)
    # Use non-strict positivity as relaxation for elimination of free length.
    inequalities=[(f'length{i}',x) for i,x in enumerate(L)]
    tips=[]
    for j,(_,d,_,row) in enumerate(vs):
        if d==1:continue
        prev=(j-1)%6+6*(j//6);theta=DROWS[vs[prev][3]]+6
        for i in range(d-1):
            ang=sum(al[k if k<10 else inv[k]] for k in range(first[j],first[j]+i+1))
            f=2*(first[j]+i)+1
            # Only use forced directions that are integer multiples of pi/6,
            # and only rays lying on terminal-bearing full ED paths.
            if f not in rayterm or not ang.is_Integer:continue
            x,y=pos[j];l=L[rayterm[f]];u,v=D[(theta-int(ang))%12];xx,yy=x+l*u,y+l*v
            tests=[yy,H*xx-yy,H*(2-xx)-yy] if j<6 else [xx,yy,A-xx,A-yy]
            inequalities.extend((f'v{j}ray{i}half{k}',expr) for k,expr in enumerate(tests))
            tips.append((j,i,xx,yy,tests))
    return inequalities,tips,pos,vs

def reject(data):
    ineq,tips,pos,vs=data
    free=set().union(*(x.free_symbols for _,x in ineq))-{A}
    assert len(free)<=1
    var=next(iter(free),None)
    lo=[];hi=[]
    for name,x in ineq:
        x=S.expand(x);c=red(x.coeff(var)) if var else ZERO;d=red(x.subs(var,0)) if var else red(x)
        if var:assert S.Poly(x,var).degree()<=1
        q=sign(c)
        if q==0:
            if sign(d)<0:return (name,str(d))
        elif q>0:lo.append((name,c,d))
        else:hi.append((name,c,d))
    # c*x+d>=0, e*x+f>=0, c>0>e. Nonnegative combination eliminates x.
    fixed=None; reason=None
    for name,c,d in lo:
        for other,e,f in hi:
            z=red(-e*d+c*f)
            if sign(z)<0:return (name+' + '+other,str(z))
            if sign(z)==0:
                fixed=red(-d*S.invert(c,A**4-3,A));reason=name+' = '+other
    if var is not None and fixed is None:return None
    def val(x):return red(x.subs(var,fixed) if var is not None else x)
    # Equality of two opposite bounds forces one exact length parameter.
    # At any ray tip on the target boundary, a physical cut root must occur.
    for name,x in ineq:
        if sign(val(x))<0:return (str(reason)+'; '+name,str(val(x)))
    for j,i,x,y,tests in tips:
        if not any(val(q)==0 for q in tests):continue
        x,y=val(x),val(y)
        roots=[k for k in range(6*(j//6),6*(j//6)+6) if vs[k][1]>1]
        if all(val(pos[k][0])-x!=0 or val(pos[k][1])-y!=0 for k in roots):
            return (str(reason)+f'; tip v{j}ray{i} is a nonroot boundary point',f'parameter={fixed}, tip=({x},{y})')
    return None

if __name__=='__main__':
    total=0
    for name,records in layouts():
        stats=Counter();vs=sum(encode(records),[]);seen=set()
        for line in Path(name+'.log').read_text().splitlines():
            z=line.split()
            if z[0]=='cut':cutcheck(vs,z[1:]);stats['cuts']+=1
            if z[0]=='record':
                mask=int(z[2]);slots=list(map(int,z[4:14]));p=list(map(int,z[15:]));seen.add((mask,tuple(slots)))
                data=constraints(records,slots,mask,p);result=reject(data)
                assert result is not None,(name,line)
                stats['geometry']+=1
                print('geometry',name,mask,*slots,'partners',*p,'certificate',*result)
            if z[0]=='summary':
                assert int(z[7])==stats['geometry']==len(seen)
        print('verified',name,dict(stats));total+=stats['geometry']
    assert total==204,total
