
from math import sin,cos,pi,log
from collections import Counter
def test(n):
    m=n//2
    r=1000+m%2
    a=(m-r)//(2*r)*2+1
    b=(m-r*a)//2
    src=Counter({a:r-b,a+2:b})
    src=+src
    assert sum(src[s]*s for s in src)==m and max(src)*r<=n
    count=0;groups=0;Htot=0;lev=0;stot=0;S=0
    while src:
        assert max(src)-min(src)<=2
        sub=Counter()
        for s,t in src.items():
            if s==1:continue
            p=(s-1)//6*2+1
            q=s-2*p
            assert p%2==q%2==1 and min(p,q)>=1 and max(p,q)*5<=s*3
            count+=t;groups+=1
            sub[p]+=2*t;sub[q]+=t
            # h=cos(q*pi/n)-cos(s*pi/n) evaluated stably
            h=2*sin((s+q)*pi/(2*n))*sin((s-q)*pi/(2*n))
            H=2*t*h
            l=sin(s*pi/n)+sin(q*pi/n)
            assert l<1/6 and h>0
            Htot+=5*H
            stot+=H*l
            S+=t*s*s
        src=sub;lev+=1
    assert 4*r*S<=5*n*n
    assert Htot<.25
    assert 2*count==m-r
    assert groups<=2*lev
    area=(m*sin(2*pi/n)-((r-b)*sin(2*pi*a/n)+b*sin(2*pi*(a+2)/n)))
    assert abs(area-stot)<1.e-13
    return count,groups,Htot,stot
vals=[(n,test(n)) for n in range(10000,100001)]
print(len(vals),'all OK. Max total height:',max(c[2] for n,c in vals))
for n in (10001,12345,50000,100000,100001,1000001,100000007,10**10,10**16+3):
    print(n,test(n))
