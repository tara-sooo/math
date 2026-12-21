# Reproduce the sign-independent interval obstruction for concurrent shields.
# Arithmetic: arbitrary-precision integers only.  No external dependencies.
from itertools import product

def add(a,b): return (a[0]+b[0],a[1]+b[1])
def scale(k,a): return (k*a[0],k*a[1]) if k>=0 else (k*a[1],k*a[0])
def mul(a,b):
    v=[x*y for x in a for y in b]
    return min(v),max(v)
def sq(a):
    t=max(a[0]*a[0],a[1]*a[1])
    return (0 if a[0]<=0<=a[1] else min(a[0]*a[0],a[1]*a[1]),t)

def impossible(x0,x1,y0,y1,N,s):
    # x in [x0,x1]/N, y in [y0,y1]/N, xi=x+i sqrt(3)y.
    x,y=(x0,x1),(y0,y1); h,z,u=[],[],[]
    for a,b in ((2,0),(-1,1),(-1,-1)):
        h.append(add((2*N,2*N),add(scale(-a,x),scale(-3*b,y))))
        z.append(add(scale(b,x),scale(-a,y)))
        u.append(add(sq(h[-1]),scale(3,sq(z[-1]))))
    for i in range(3):
        j=(i-1)%3
        m=add(add(mul(h[i],h[j]),scale(3*s[i]*s[j],mul(z[i],z[j]))),
              add(scale(s[i],mul(z[i],h[j])),scale(-s[j],mul(h[i],z[j]))))
        lhs=mul((805,807),mul(sq(u[i]),u[j]))
        rhs=scale(1000*(2*N)**2,sq(m))
        if lhs[1]<rhs[0] or rhs[1]<lhs[0]: return True
    return False

def run(s):
    cells=[(-1,1,-1,1)]; N=2; levels=[]
    while cells and N<=2**18:
        keep=[]; n=len(cells)
        for x0,x1,y0,y1 in cells:
            if impossible(x0,x1,y0,y1,N,s): continue
            xm,ym=x0+x1,y0+y1
            for xx in ((2*x0,xm),(xm,2*x1)):
                for yy in ((2*y0,ym),(ym,2*y1)):
                    keep.append((*xx,*yy))
        levels.append((N,n,len(keep)//4))
        cells=keep; N*=2
    assert not cells, (s,N,len(cells))
    return levels

if __name__=='__main__':
    for s in product((-1,1),repeat=3):
        levels=run(s)
        print(s,'tested',sum(x[1] for x in levels),'last denominator',levels[-1][0])
