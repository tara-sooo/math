"""Intersect the B8 profile filter with specific A30/A32/F23 results.
This is a record-level filter only; no additional metric reconstruction.
"""
from colored_profiles import *
from hex_lengths import row_sigs,mate_ok

def pentagon(part,rec,aa,bb):
    y=next(i for i,(t,s) in enumerate(part) if t==5)
    p,q,beta,ap,bs=rec[y]
    if beta:return False # F23.1
    # A30.2: only the free-cycle flat case of (5,2;2,3) remains.
    if (part[y],p,q)==((5,2),2,3):
        if part!=((0,2),(5,2)):return False
        if rec[0]!=(1,0,0,(0,0,1,0,0,0,0),ZERO):return False
        if aa!=(0,0,0,0,0,0,1) or bb!=(0,0,1,0,0,0,0):return False
    return True

def octagon(part,rec,aa,bb,a,b):
    if aa!=ZERO or bb!=ZERO or any(r[2] for r in rec):return False # A32
    sig=sorted((t,s,r[0],r[1]) for (t,s),r in zip(part,rec))
    A=(4,0,1,2);B0=(2,1,1,1);C=(0,2,1,0);L=(4,2,2,2);H=(2,3,2,1)
    if sig not in [sorted(x) for x in [(A,A,C,C),(A,B0,B0,C),(B0,)*4,(L,B0,B0),(H,A,B0)]]:return False
    f=F(a)+F(b)
    if not f:
        if sig==sorted((A,A,C,C)):
            return B(a)==B(b)==2 and a[4]==0 and b[4]==2 and b[:4]==(0,0,2,0)
        if sig==sorted((H,A,B0)):
            return B(a)==0 and B(b)==2 and a[4]==0 and b[4]==1 and b[:4]==(1,0,2,0)
        return False
    if sig in (sorted((A,B0,B0,C)),sorted((B0,)*4)):
        if B(a)!=0 or f+B(b)!=4 or F(a)>1:return False
        if sig==sorted((A,B0,B0,C)) and F(a)!=1:return False
        if sig==sorted((B0,)*4) and a[4]!=0:return False
    return True

def main():
    for n in (5,6,8):
        _,cs=run(n);co=Counter();reject=Counter();pre=0
        for part,rec,aa,bb in sorted(cs):
            a,b=totals(part,rec,aa,bb);f=F(a)+F(b);h=CAP[n]
            if n==6 and any(t==6 for t,s in part):continue
            if not accepts(n,part,rec):continue
            if n+split(a)>h*J(a) or n+a[0]+2*a[1]>3*h:continue
            if not check(n,part,rec,aa,bb,f):continue
            pre+=1
            if n==5 and not pentagon(part,rec,aa,bb):reject['A30/F23']+=1;continue
            if n==6 and f==0:
                P=row_sigs(6,side_record(part,rec,aa,0),3);S=row_sigs(4,side_record(part,rec,bb,1),2)
                if not any(mate_ok(p,s) for p in P for s in S):reject['length']+=1;continue
            if n==8 and not octagon(part,rec,aa,bb,a,b):reject['A32']+=1;continue
            co[part,f]+=1
        print('CROSS_RESULT',n,'before',pre,'after',sum(co.values()),'rejected',dict(reject))
        for part in sorted({p for p,f in co}):print(part,*[co[part,f] for f in range(5)])
if __name__=='__main__':main()
