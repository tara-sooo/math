#!/usr/bin/env python3
"""Certificate of the opposite-Z 30-degree obstruction (W=2 R15 twenty).
Verify with Python standard library: python3 verify_z_gap.py cert-z-gap.json.gz.b85
Generate the LP suggestions (verified by integer arithmetic at each leaf):
OPENBLAS_NUM_THREADS=1 python3 verify_z_gap.py --generate cert-z-gap.json
"""
import sys,json,math
S=10**10
def ceildiv(x,y):return -((-x)//y)
class I:
    __slots__=('lo','hi')
    def __init__(self,l,h=None):self.lo=l;self.hi=l if h is None else h
    def __add__(self,y):return I(self.lo+y.lo,self.hi+y.hi)
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,y):return self+(-y)
    def __mul__(self,y):
        w=[self.lo*y.lo,self.lo*y.hi,self.hi*y.lo,self.hi*y.hi]
        return I(min(w)//S,ceildiv(max(w),S))
    def __truediv__(self,y):
        assert y.lo>0
        return self*I(S*S//y.hi,ceildiv(S*S,y.lo))
    def sqroot(self):
        assert self.lo>=0
        low=math.isqrt(self.lo*S);v=self.hi*S;j=math.isqrt(v)
        return I(low,j+(j*j<v))
    def mid(self):return (self.hi+self.lo)/(2*S)
o=I(0);one=I(S);two=I(2*S);half=I(S//2)
rt2=two.sqroot();diag=half*rt2;h=(half*(rt2-one)).sqroot();apot=((one+rt2)*I(S//8)).sqroot()
basis=[(one,o),(diag,diag),(o,one),(-diag,diag),(-one,o),(-diag,-diag),(o,-one),(diag,-diag)]
# Any true placement has |origin coordinates|<.595 and |relative coordinates|<1.19.
wbound=[595*S//1000,595*S//1000,119*S//100,119*S//100]
def cs(u):
    u2=u*u;d=one+u2
    return (one-u2)/d,(two*u)/d
def coefficients(box,b):
    ul,ur,vl,vr=box
    c,s=cs(I(ul,ur));C,V=cs(I(vl,vr))
    p=(c-s)*diag;q=(c+s)*diag;k=s/c;d=q/p
    hp=h*p;hq=h*q
    z=[(o,o),(c,s),(hp,hq),(c-hp,s-hq)]
    zz=[(x,-y) for x,y in z]
    ans=[]
    for aa in [0,1]:
        pts=z if aa==0 else zz
        for i,j in basis:
            u=i*C-j*V;v=i*V+j*C
            dots=[a*u+e*v for a,e in pts]
            hyp=I(max(a.lo for a in dots),max(a.hi for a in dots))
            ans.append(([u,v,u if aa else o,v if aa else o],apot-hyp))
    ans.append(([o,o,-one,o],o))
    ans.append(([o,o,k,-one],-h*(q+k*p)))
    ans.append(([o,o,-k,-one],-two*s))
    if b==0:ans.append(([o,o,-d,one],o))
    else:ans.append(([o,o,-d,-one],-two*h*q))
    return ans
def valid(A,weights):
    if any(n<0 or not isinstance(n,int) for n in weights) or len(weights)!=len(A) or not any(weights):return False
    rhs=sum(r.hi*n for (_,r),n in zip(A,weights))
    lo=[sum(a[i].lo*n for (a,_),n in zip(A,weights)) for i in range(4)]
    hi=[sum(a[i].hi*n for (a,_),n in zip(A,weights)) for i in range(4)]
    return rhs*S+sum(w*max(abs(L),abs(H)) for w,L,H in zip(wbound,lo,hi))<0
def suggest(box,b):
    from scipy.optimize import linprog
    u=(box[0]+box[1])//2;v=(box[2]+box[3])//2;A=coefficients((u,u,v,v),b)
    ma=[[z.mid() for z in a]+[-1 if i<16 else 0] for i,(a,r) in enumerate(A)]
    # positive optimum = required increase in apothem
    sol=linprog([0,0,0,0,1],A_ub=ma,b_ub=[r.mid() for _,r in A],bounds=[(None,None)]*5,method='highs')
    if sol.status!=0:return [0]*len(A)
    return [max(0,round(-float(n)*10**7)) for n in sol.ineqlin.marginals]
# tan(7.5 deg)<.132, tan(22.5 deg)<.415; symmetry permits octagon frame phi in [0,45 deg].
box0=(-132*S//1000,132*S//1000,0,415*S//1000)
def split(box):
    i=0 if box[1]-box[0] >= box[3]-box[2] else 2
    m=(box[i]+box[i+1])//2
    a=list(box);d=a.copy();a[i+1]=m;d[i]=m
    assert m>box[i] and m<box[i+1]
    return tuple(a),tuple(d)
def sparse(weights):return [[i,n] for i,n in enumerate(weights) if n]
nleaves=0;maxdepth=0
def gen(box,b,level=0,old=None):
    global nleaves,maxdepth
    A=coefficients(box,b)
    w=old
    if w is None or not valid(A,w):w=suggest(box,b)
    if valid(A,w):
        nleaves+=1;maxdepth=max(maxdepth,level)
        return {'w':sparse(w)}
    assert level<45,('unresolved',box,b)
    return [gen(a,b,level+1,w) for a in split(box)]
def check(box,b,node,level=0):
    global nleaves,maxdepth
    if isinstance(node,dict):
        assert set(node)=={'w'}
        a=coefficients(box,b);w=[0]*len(a)
        for i,n in node['w']:
            assert isinstance(i,int) and 0<=i<len(a) and n>0 and w[i]==0;w[i]=n
        assert valid(a,w),(b,box,w)
        nleaves+=1;maxdepth=max(maxdepth,level);return
    assert isinstance(node,list) and len(node)==2 and level<45
    for s,tree in zip(split(box),node):check(s,b,tree,level+1)
if __name__=='__main__':
    if '--generate' in sys.argv:
        n=sys.argv.index('--generate');fn=sys.argv[n+1];tree=[gen(box0,b) for b in (0,1)]
        with open(fn,'w') as f:json.dump(tree,f,separators=(',',':'))
        print('generated',nleaves,maxdepth,flush=True)
    else:fn=sys.argv[1]
    if fn.endswith(".gz.b85"):
        import base64,gzip,hashlib,os
        if os.path.isfile(fn):
            with open(fn,"rb") as f: data=f.read()
        else:
            data=b""
            for part in range(1,5):
                with open(fn+f".part{part:02d}","rb") as f: data+=f.read()
        rec=gzip.decompress(base64.b85decode(b"".join(data.split())))
        assert hashlib.sha256(rec).hexdigest()=="b1d11ff997b76fb532af5b0aa73dd951b72b601baf39845d5db77454bdf6ec55"
        tree=json.loads(rec)
    else:
        with open(fn) as f:tree=json.load(f)
    assert isinstance(tree,list) and len(tree)==2 and __debug__
    nleaves=0;maxdepth=0
    for b in (0,1):check(box0,b,tree[b])
    print('integer interval certificate passed; branches=2, rectangles=',nleaves,'max depth=',maxdepth)
