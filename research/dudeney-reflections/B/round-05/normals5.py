"""Necessary terminal normal and endpoint role test from A17, no word cutoff."""
from pathlib import Path
from collections import Counter
from verify5 import origins,encode

def endpoint_dets(e,slots,mask,p):
    vs=sum(encode(e),[]);first=[];k=0;local={};end={};starts=[]
    for _,d,_,_ in vs:first.append(k);k+=d
    for i,(_,d,_,_) in enumerate(vs):
        for j in range(d-1):
            a=2*(first[i]+j)+1;b=a+1;local[a]=b;local[b]=a
        a=2*(first[i]+d-1)+1;b=2*first[(i+1)%6+6*(i//6)];starts.append(a);end[a]=(i,0);end[b]=(i,1)
    link={}
    for i,j in enumerate(slots):
        for k in (0,1):a=2*i+k;b=2*j+(k^((mask>>i)&1));link[a]=b;link[b]=a
    out=[]
    for i,j in enumerate(p):
        if i>j:continue
        x=starts[i]
        for n in range(1,21):
            x=link[x]
            if x in end:break
            x=local[x]
        else:raise AssertionError('flag cycle')
        dest,role=end[x];assert dest==j
        # role-preserving iff role=0, sign of endpoint bijection = (-1)^(N-1) det H.
        cross=(i<6)!=(j<6);assert n%2==cross
        det=(1 if role==0 else -1)*(1 if cross else -1)
        out.append((i,j,det))
    return vs,out

def classify(e,slots,mask,p):
    vs,paths=endpoint_dets(e,slots,mask,p)
    cross=[(i,j,d) for i,j,d in paths if i<6<=j]
    if not cross:return ('unanchored',)
    i,j,d0=cross[0];row=lambda i:vs[i][3];n0=(4*row(i)-3)%12;s0=row(j)
    def n(i):return (4*row(i)-3)%12 if i<6 else (n0+d0*3*(row(i)-s0))%12
    # Finite nonidentity mixed R: rational-axis reversal implies totally real field,
    # excluded by C13/F10. Same-sign case obeys these constraints as well.
    uniform=all(d==(d0 if i<6<=j else 1) for i,j,d in paths)
    axes=[]
    for axis in (0,2,4):
        ok=True
        for i,j,d in paths:
            c=i<6<=j;eps=d*d0 if c else d
            dest=(n(j)+(0 if c else 6))%12
            if (n(i) if eps==1 else (2*axis-n(i))%12)!=dest:ok=False;break
        if ok:axes.append(axis)
    return ('finite_or_same_sign' if uniform else '',*('infinite_axis_'+str(a) for a in axes))

if __name__=='__main__':
    groups=list(origins());count=Counter();phys=Counter()
    for l in Path('geometry5.log').read_text().splitlines():
        if not l.startswith('survive '):continue
        z=l.split();i,mask=map(int,z[1:3]);slots=list(map(int,z[4:14]));p=list(map(int,z[15:27]));r=classify(groups[i],slots,mask,p)
        count[r]+=1
        if any(r):
            print('survive_normal',r,l)
        else:print('reject_normal',l)
    print('normal_summary',dict(count))
