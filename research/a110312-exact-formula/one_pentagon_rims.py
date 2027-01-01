#!/usr/bin/env python3
"""Exact exterior pairing enumeration for the one retained pentagon/three owner problem."""
import itertools,collections,functools,math,json,sys
from fractions import Fraction as F
# CCW positive boundary; D start NE, E start H corner with maximal x near negative y.
D,E=range(7),range(7,16)
POS={0,5,6,10}
NEG={2,3,7,8,12,13,14,15}
IR=[(1,11),(4,9)] # each pair has same interior angle, D then E
# Side lengths in units 1/2, pair (u,v) represents u*a+v, a=sqrt(2+2sqrt2)
LL=[(1,-1),(0,1),(0,2),(0,1),(1,1),(2,0),(2,0),
    (0,2),(0,1),(1,-1),(1,1),(0,1),(0,2),(0,2),(0,2),(0,2)]
def neg(x):return (-x[0],-x[1])
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return add(x,neg(y))
def scale(x,s):return (x[0]*s,x[1]*s)
def sgn(x):
    a,b=x
    if not a:return (b>0)-(b<0)
    if a<0:return -sgn((-a,-b))
    if b>=0:return 1
    z=F(b*b,a*a)-2
    if z<=0:return 1
    return (8>z*z)-(8<z*z) # sqrt(2+2sqrt2)>-b/a iff 8>(b²/a²-2)²
def spans(cuts):
    cnt=[1]*16
    for r in cuts:cnt[r]+=1
    rows=[];row=[];site=[];nxt=[];prv=[];i=0
    for r,k in enumerate(cnt):
        rows.append(list(range(i,i+k)));row += [r]*k;site += [r]+[None]*(k-1);i+=k
    for rid in (D,E):
        ss=[i for r in rid for i in rows[r]]
        nxt+=ss[1:]+ss[:1];prv+=ss[-1:]+ss[:-1]
    return rows,row,site,nxt,prv
def linear(A,b): # A x_i=b in Q(a), affine linear; free variables are full scalars.
    n=len(A[0]) if A else 0
    B=[list(map(F,line))+list(map(F,v)) for line,v in zip(A,b)]; piv=[]
    for j in range(n):
        s=next((s for s in range(len(piv),len(B)) if B[s][j]),None)
        if s is None:continue
        i=len(piv);B[i],B[s]=B[s],B[i];t=B[i][j];B[i]=[x/t for x in B[i]]
        for k in range(len(B)):
            if k!=i and B[k][j]:
                t=B[k][j];B[k]=[x-t*y for x,y in zip(B[k],B[i])]
        piv.append(j)
    if any(any(row[-2:]) for row in B[len(piv):]):return None
    f=[j for j in range(n) if j not in piv]
    form=[None]*n
    for i,j in enumerate(piv):form[j]=tuple(B[i][-2:])+tuple(-B[i][u] for u in f)
    for t,j in enumerate(f):form[j]=(0,0)+tuple(int(l==t) for l in range(len(f)))
    return f,form
@functools.lru_cache(None)
def graph_positive(G):
    # G is a sorted tuple (small,large row), variable per exterior pair.
    cnt=[sum((i==r)+(j==r) for i,j in G) for r in range(16)]
    b=list(LL);small=[];fixed={}
    for k,(r,s) in enumerate(G):
        if cnt[r]==1 or cnt[s]==1:
            if cnt[r]==cnt[s]==1 and LL[r]!=LL[s]:return None
            val=LL[r] if cnt[r]==1 else LL[s]
            fixed[k]=val;b[r]=sub(b[r],val);b[s]=sub(b[s],val)
        else:small.append(k)
    if any(sgn(v)<0 for v in b):return None
    A=[[int(G[k][0]==r)+int(G[k][1]==r) for k in small] for r in range(16)]
    L=linear(A,b)
    if L is None:return None
    f,forms=L
    n=len(small);d=len(f)
    if not d:
        if any(sgn(v)<1 for v in forms):return None
    else:
        # Compact polytope: variable k can be positive somewhere iff positive at some vertex.
        pos=set()
        for zero in itertools.combinations(range(n),d):
            aa=A+[[int(i==j) for j in range(n)] for i in zero]
            U=linear(aa,b+[(0,0)]*d)
            if U is None or U[0]:continue
            vals=U[1];sig=[sgn(v) for v in vals]
            if min(sig)>=0:pos.update(i for i,s in enumerate(sig) if s>0)
        if len(pos)<n:return None
    for k,v in zip(small,forms):fixed[k]=v
    return d,tuple(tuple(fixed[i])+(0,)*(2+d-len(fixed[i])) for i in range(len(G)))
def rr(r):return (r+1) if r!=6 and r!=15 else (0 if r==6 else 7)
def forced_pairs(rows,prv,sw):
    out=[]
    for (d,e),s in zip(IR,sw):
        id,ie=rows[d][0],rows[e][0]
        # match outgoing D->outgoing E and incoming->incoming if sw=0. FF stores endpoint reversal.
        pair=[(id,ie,0),(prv[id],prv[ie],0)] if not s else [(id,prv[ie],1),(prv[id],ie,1)]
        out+=pair
    return out
def search(w,emit=None):
    c=collections.Counter();examples=[];stage=collections.Counter();keys=collections.Counter()
    for cuts in itertools.combinations_with_replacement(range(16),w):
        rows,row,site,nxt,prv=spans(cuts);n=len(row)
        def compat(i,j):
            u,v=row[i],row[j];l,m=len(rows[u]),len(rows[v])
            if l==m==1:return LL[u]==LL[v]
            if l==1:return sgn(sub(LL[v],LL[u]))>0
            if m==1:return sgn(sub(LL[u],LL[v]))>0
            return True
        for sw in itertools.product(range(2),repeat=2):
            P=forced_pairs(rows,prv,sw)
            used={x for a,b,t in P for x in (a,b)};assert len(used)==8
            if any(not compat(i,j) for i,j,sg in P):continue
            stage['cut+sw allow forced lengths']+=1
            rem=set(range(n))-used
            def visit(A,R):
                if R:
                    active={i:[j for j in R if j!=i and compat(i,j)] for i in R}
                    i=min(R,key=lambda i:(len(active[i]),i))
                    for j in active[i]:visit(A+[(i,j)],R-{i,j})
                    return
                stage['unsigned preliminary']+=1
                U=[(i,j) for i,j,t in P]+A
                order=sorted(range(len(U)),key=lambda x:tuple(sorted((row[U[x][0]],row[U[x][1]]))))
                key=tuple(tuple(sorted((row[U[x][0]],row[U[x][1]]))) for x in order)
                positive=graph_positive(key)
                if positive is None:return
                d,fmt=positive;L=[None]*len(U)
                for k,v in zip(order,fmt):L[k]=v
                stage['unsigned positive']+=1
                for ss in itertools.product(range(2),repeat=len(A)):
                    # union the two images of each slot's ends
                    T=P+[(i,j,k) for (i,j),k in zip(A,ss)];h=list(range(n))
                    def root(i):
                        while h[i]!=i:i=h[i]
                        return i
                    for i,j,s in T:
                        h[root(i)]=root(nxt[j] if s else j)
                        h[root(nxt[i])]=root(j if s else nxt[j])
                    comp=collections.defaultdict(list)
                    for i in range(n):comp[root(i)].append(i)
                    if len(comp)!=4+w//2:continue
                    valid=True;cs=[]
                    for G0 in comp.values():
                        L0=[site[i] for i in G0]; S={x for x in L0 if x is not None}
                        if any(S==set(ir) and len(G0)==2 for ir in IR):
                            cs.append((tuple(sorted(G0)),0,0));continue
                        if not S.issubset(POS|NEG):valid=False;break
                        p=len(S&POS);q=len(S&NEG);vv=len(L0)-len(S)
                        if (2*p-q)%4 or (2*p+q)%4 or (2*p+q)//4+vv!=2:valid=False;break
                        delta=(2*p-q)//4;p0=(len(G0)-2-delta)//2;q0=(len(G0)-2+delta)//2
                        cs.append((tuple(sorted(G0)),p0,q0))
                    if not valid:continue
                    c['all']+=1;c['free '+str(d)]+=1;keys[cuts,sw]+=1
                    if emit:
                        emit((cuts,sw,T,cs,L,d))
                    if len(examples)<3:examples.append((cuts,sw,T,cs,L,d))
            visit([],rem)
    return stage,c,keys,examples
if __name__=='__main__':
    from argparse import ArgumentParser
    p=ArgumentParser();p.add_argument('w',type=int,nargs='*',default=[0,2,4]);p.add_argument('--out');args=p.parse_args()
    out=open(args.out,'w') if args.out else None
    def dump(x):
        cuts,sw,T,cs,L,d=x
        out.write(json.dumps([cuts,sw,T,cs,[[str(z) for z in v] for v in L],d],separators=(',',':'))+'\n')
    for w in args.w:
        stage,c,k,ex=search(w,dump if out else None);print('W',w,dict(stage),dict(c),'cut patterns',len(k),'cache',graph_positive.cache_info(),flush=True)
        for kk,v in k.items():
            if len(k)<75:print(kk,v)
