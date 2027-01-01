"""All dyadic places, including non-conjugation-fixed places: the Hensel 52.
Replays 11 norm-compatible quotients, 11 central certificates and all 4 x 32
connector branches per quotient. Standard Python. No T cutoff.
"""
from itertools import product
from verify_octagon_disk import cases,evaluate,walk
from verify_octagon_rim import select
from verify_octagon_pairings import matrices
from verify_octagon_two_flats import subgroup
from verify_octagon_hensel_tangent import simple_rows
from verify_octagon_local_reductions import outer,km,kc

CERTS=[
 (0x1,0x0,0x6,0x104000,0x0,0xaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaa,0x0,0x0,0x0),
 (0x1,0x1,0x6,0x155400,0x0,0x6666666666666666,0x0,0x0,0x30,0x0),
 (0x1,0x2,0x6,0x12e800,0x0,0x6666666666666666,0x6666666666666666,0x0,0x30,0x0),
 (0x1,0x3,0x6,0x104000,0x0,0xaaaaaaaaaaaaaaaa,0x6666666666666666,0x0,0x0,0x0),
 (0xb,0x0,0x8,0x808104000,0x0,0xaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaa,0x0,0x0,0x0),
 (0xb,0x5,0x8,0x808104000,0x0,0xaaaaaaaaaaaaaaaa,0x6666666666666666,0x0,0x0,0x0),
 (0xb,0xa,0x8,0x808104000,0x0,0xaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaa,0x0,0x0,0x0),
 (0xb,0xf,0x8,0x808104000,0x0,0xaaaaaaaaaaaaaaaa,0x6666666666666666,0x0,0x0,0x0),
 (0xb,0x1,0x6,0x155400,0x0,0x6666666666666666,0x0,0x0,0x30,0x0),
 (0xb,0x2,0x6,0x12e800,0x0,0x6666666666666666,0x6666666666666666,0x0,0x30,0x0),
 (0xb,0x3,0x6,0x104000,0x0,0xaaaaaaaaaaaaaaaa,0x6666666666666666,0x0,0x0,0x0),
]
def add(D,x):
    while x:
        j=x.bit_length()-1
        if j not in D: D[j]=x;return
        x^=D[j]
def red(D,x):
    for j in sorted(D, reverse=True):
        if x>>j&1:x^=D[j]
    return x
class Ring:
    def __init__(self,row):
        self.u,l,self.n,self.F,*vals=row;self.st=vals[:3];self.lin=vals[3:]
        self.z=self.u|(self.bp(km(self.u,l))<<4);self.s=16
        N=1<<self.n
        self.gs=[(r,q,d) for d in (1,-1) for q in range(4) for r in range(8)]
        self.ix={g:i for i,g in enumerate(self.gs)}
        self.gm=[[self.ix[(r+d*b)%8,(q+d*k)%4,d*e] for b,k,e in self.gs] for r,q,d in self.gs]
        self.gi=[self.ix[-r*d%8,-q*d%4,d] for r,q,d in self.gs]
        self.act=[[self.mm(self.unit(r,q),self.cc(x) if d<0 else x) for x in range(N)] for r,q,d in self.gs]
        assert self.mm(self.z,self.z)==1 and self.cc(self.z)==self.z
        assert all(self.cc(self.cc(x))==x for x in range(N))
    def bp(self,b):return ((b^(b>>2))&3) if self.n==6 else b&15
    def mm(self,x,y):
        a,b=x&15,x>>4;c,d=y&15,y>>4
        return km(a,c)|(self.bp(km(a,d)^km(b,c))<<4)
    def cc(self,x):return kc(x&15)|(self.bp(kc(x>>4))<<4)
    def unit(self,r,q):return self.mm(1<<(r%4),self.z if q%2 else 1)
    def act1(self,g,x):return self.act[self.ix[g]][x]
    def aff(self,a,b):
        # pairs (formal angle index, additive translation vector)
        return self.gm[a[0]][b[0]],a[1]^self.act[a[0]][b[1]]
    def inv(self,a):
        j=self.gi[a[0]];return j,self.act[j][a[1]]
    def xy(self,lb):
        t,f,g=lb[:3];x=[0];mid=[]
        for j in range(7):x.append(x[-1]^(1<<(j%4)))
        b=17 if f else 0
        for j in range(4):
            x.append(b);rr=1<<((2*j)%4)
            if j in (0,t):mid.append(b^self.mm(rr,17 if (f if j==0 else g) else 1))
            b^=self.mm(rr,16)
        return x+mid
    def f(self,v,w):
        return sum((v>>i&1)*(w>>j&1)*(self.F>>(i*(i+1)//2+j)&1)
                   for i in range(self.n) for j in range(i+1))%2
    def edge(self,t,r,q,o):
        u=self.mm((1,16,17)[t],self.unit(r,q))
        return u,self.st[t]>>((r%8*4+q%4)*2+int(o<0))&1
    def cert(self):
        for j,g in enumerate([(1,0,1),(0,1,1),(0,0,-1)]):
            b,k,d=g;v=[self.act1(g,1<<i) for i in range(self.n)]
            E=[[self.f(v[i],v[h])^self.f(1<<i,1<<h) for h in range(self.n)] for i in range(self.n)]
            assert all(E[i][i]==0 and all(E[i][h]==E[h][i] for h in range(self.n)) for i in range(self.n))
            for t,r,q,o in product(range(3),range(8),range(4),[-1,1]):
                x,y=self.edge(t,r,q,o)
                assert self.edge(t,r+4,q,-o)==(x,y^self.f(x,x))
                co=(x&self.lin[j]).bit_count()+sum(E[i][h]*(x>>i&1)*(x>>h&1)
                    for i in range(self.n) for h in range(i))
                assert self.edge(t,b+d*r,k+d*q,o)==(self.act1(g,x),y^(co%2))
    def word(self,w):
        x=y=0
        for b,r,q,o in w:
            v,j=self.edge(2 if b==0 else 1 if b==1 else 0,r,q,o)
            y^=j^self.f(x,v);x^=v
        assert x==0
        return y
    def check_step2(self,lb,links,X,Y):
        xy=self.xy(lb);tc=[]
        for i,(d,r) in enumerate(matrices(lb)):
            j=self.ix[r,0,d];a,b=links[2*i];tt=xy[b]^self.act[j][xy[a]]
            a,b=links[2*i+1];assert xy[b]==tt^self.act[j][xy[a]]
            tc.append((j,tt))
        assert tc[2]==(0,0)
        c=(0,0)
        for v,i in walk(links,min(Y)):
            g=tc[i//2];c=self.aff(g if links[i][0]==v else self.inv(g),c)
        counts=[0,0]
        for r,q,d in product(range(8),[-1,1],[-1,1]):
            j=self.ix[r,q%4,d];B=(j,xy[min(Y)]^self.act[j][xy[min(X)]])
            gs=tc+[B];G=[0];rep={0:0};tag={0:0};U={};K={}
            for a in G:
                for h,(b,v) in enumerate(gs):
                    k=self.gm[a][b];v=self.act[a][v]^rep[a];w=tag[a]^(1<<h)
                    if k not in rep:G.append(k);rep[k]=v;tag[k]=w
                    else:
                        x=v^rep[k];add(U,x);add(K,x|((w^tag[k])<<self.n))
            # Rank of the full affine group's elementary 2-abelianization.
            if 8-len(K)+len(U)>3:counts[0]+=1;continue
            H=[a for a in G if (self.gs[a][1]-q*(self.gs[a][2]<0))%4==0]
            st=min(self.gs[a][0] for a in H if self.gs[a][2]>0 and self.gs[a][0])
            j0=self.ix[st,0,1];j1=next(a for a in H if self.gs[a][2]<0)
            R=(j0,rep[j0]);S=(j1,rep[j1]);W={}
            for a in H:
                for v in U.values():add(W,v^self.act[a][v])
            k=self.aff(self.aff(self.inv(R),self.inv(S)),self.aff(R,S))
            def quot(a):return a[0],red(W,a[1])
            pp=set();a=(0,0)
            while quot(a) not in pp:pp.add(quot(a));a=self.aff(a,k)
            assert quot(c) not in pp
            counts[1]+=1
        return counts
def main():
    TAB={lb:(links,select(x,y),y if select(x,y)==x else x) for lb,links,disk,x,y,st in cases()
         if evaluate(lb,links,disk)[0]!='impossible'}
    from verify_octagon_dyadic_phase import entries
    lbs={i:lb for i,lb,*_ in entries()}
    target={i for i,l,w,st,bad in simple_rows() if bad}
    four={185,189,219,223};adj=target-four;assert len(adj)==48
    for row in CERTS:
        M=Ring(row);M.cert();counts=[0,0]
        for i in adj:
            lb=lbs[i];assert subgroup(matrices(lb))==1
            H,S=outer(lb);assert M.word(H)!=M.word(S)
        for i in four:
            lb=lbs[i];assert subgroup(matrices(lb))==2
            a,b=M.check_step2(lb,*TAB[lb]);counts[0]+=a;counts[1]+=b
        assert sum(counts)==128
        print('u,l,dim',row[:3], 'oriented',len(adj),'rank / commutator branches',*counts)
    assert len(CERTS)==11
    print('All 52 Hensel labels fail at every dyadic place of residue z=1.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('use Python without -O')
    main()
