"""Exact local conditions for phases that are ratios of two finite grid-chain displacements.
Input is a list of rows [a,b,c,d,e,f,g,j,q], representing
z=(a+b*sqrt(2)+(c+d*sqrt(2))*h + i*(e+f*sqrt(2)+(g+j*sqrt(2))*h))/q.
Uses standard Python only. Stronger odd conductor tests when the numerator and q share primes."""
import collections,functools,itertools,json,math,sys
def v2(n):
    n=abs(n);assert n;return (n&-n).bit_length()-1
def normB(row):
    a,b,c,d,e,f,g,j,q=row
    n=c*c+2*d*d+g*g+2*j*j; m=2*(c*d+g*j)
    return abs(n*n-2*m*m)
def nu(row):return v2(normB(row))-4*v2(row[-1])
def oddfac(n):
    out=[];n//=n&-n # take the odd part
    t=3
    while t*t<=n:
        if n%t==0:
            k=0
            while n%t==0:n//=t;k+=1
            out.append((t,k))
        t+=2
    if n>1:out.append((n,1))
    return out
def sqrtp(n,p):
    n%=p
    if n==0:return 0
    assert pow(n,(p-1)//2,p)==1
    if p%4==3:return pow(n,(p+1)//4,p)
    q=p-1;s=0
    while q%2==0:q//=2;s+=1
    a=2
    while pow(a,(p-1)//2,p)==1:a+=1
    c=pow(a,q,p);x=pow(n,(q+1)//2,p);t=pow(n,q,p);m=s
    while t!=1:
        i=1;u=t*t%p
        while u!=1:i+=1;u=u*u%p
        b=pow(c,1<<(m-i-1),p);x=x*b%p;t=t*b*b%p;c=b*b%p;m=i
    return x
def sqrtpk(n,p,k):
    t=sqrtp(n,p)
    for j in range(2,k+1):
        q=p**j;t=(t-(t*t-n)*pow(2*t,-1,q))%q
    assert (t*t-n)%p**k==0
    return t
@functools.lru_cache(None)
def primes(p,k):
    # Factors over unramified p-adic completions; coefficients low-to-high, omit monic top.
    if p%8==1:
        i=sqrtpk(-1,p,k);a=sqrtpk(i,p,k);b=sqrtpk(-i,p,k)
        return [(a,),(-a,),(b,),(-b,)]
    if p%8==3:
        t=sqrtpk(-2,p,k);return [(-1,t),(-1,-t)]
    if p%8==5:
        t=sqrtpk(-1,p,k);return [(t,0),(-t,0)]
    t=sqrtpk(2,p,k);return [(1,t),(1,-t)]
def rem(vec,F,pn):
    rr=list(vec)
    for j in range(len(rr)-1,len(F)-1,-1):
        b=rr[j]
        for t,a in enumerate(F):rr[j-len(F)+t]-=b*a
    return tuple(t%pn for t in rr[:len(F)])
def bad_odd(row):
    a,b,c,d,e,f,g,j,q=row
    A=(a,b+f,e,f-b);B=(c,d+j,g,j-d)
    for p,k in oddfac(q):
        pk=p**k
        for F in primes(p,k+1):
            if any(rem(B,F,p*pk)):continue
            r=rem(A,F,p*pk)
            if not any(t%pk for t in r) and any(r):return p
    return 0
def rot(x):
    a,b,c,d=x;return 2*b,a,2*d,c
def add(x,y):return tuple(t+w for t,w in zip(x,y))
def sub(x,y):return tuple(t-w for t,w in zip(x,y))
def twist(v):
    x,y=v[:4],v[4:8]
    w=rot(sub(x,y))+rot(add(x,y))+(2*v[-1],)
    g=math.gcd(*w);return tuple(a//g for a in w)
def quartic(v):
    n=0
    for _ in range(8):
        a,b,c,d,e,f,g,j,q=v
        if c==d==0:
            # Re(z) in K0, z not in K by previous filtering => Im(z) is pure h.
            assert (g or j) and e==f==0
            # y/(i h*pi)= (g+j*pi)/(pi*(q+a+b*pi)).
            u,w=2*b,q+a
            D=u*u-2*w*w;assert D
            A=g*u-2*j*w;B=j*u-g*w
            if A%D or B%D or abs(A*A-2*B*B)!=D*D:return -1
            n+=1
        v=twist(v)
    return n
def classify(rows):
    c=collections.Counter()
    sn=collections.Counter();bn=collections.Counter();qq=collections.Counter()
    valid=[]
    for v in rows:
        n=nu(v)
        sn[n]+=1
        if n not in (1,2,4,6): c['dyadic']+=1;continue
        p=bad_odd(v)
        if p:c['odd_exact']+=1;bn[p]+=1;continue
        j=quartic(v);qq[n,j]+=1
        if j<0:c['quartic']+=1;continue
        valid.append((tuple(v),n,j))
    print('nu',sorted(sn.items()),'filters',dict(c),'exact odd rational primes',sorted(bn.items()),
          'pre-quartic census',sorted(qq.items()),'final',len(valid))
    return valid
if __name__=='__main__':
    with open(sys.argv[1]) as f: rows=json.load(f)
    v=classify(rows)
    if len(sys.argv)>2:
        with open(sys.argv[2],'w') as f:json.dump(v,f,separators=(',',':'));f.write('\n')
