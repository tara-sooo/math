"""Resource maxima of retained abstract profiles (not physical realizability)."""
from profiles import run,add,ZERO,B,F

def totals(part,records,aa,bb):
    a,b=aa,bb
    for _,_,_,x,y in records:a=add(a,x);b=add(b,y)
    return a,b

def bound(n,a,b):
    f=F(a)+F(b);bt=B(a)+B(b);i=sum(a[4:])+sum(b[4:])
    # n+4 target corners, 8 Euler resources, B extra boundary vertices,
    # 2 per interior junction, -1 per flat; <=2 extra degree-two marks/flat.
    d=n+4+8+bt+2*i-f
    assert d%2==0
    # raw length variable bound: (B_ext + 2*branch_rows + F)/2,
    # with branch_rows <= F. Full ED leaf bound is twice this upper bound.
    terminals=n+4+bt+3*f
    return f,d//2,d//2+2*f,terminals//2*2,terminals//2,n+4+f

if __name__=='__main__':
    for n in (5,6,8):
        _,cases=run(n)
        rows=[]
        for part,rec,aa,bb in cases:
            a,b=totals(part,rec,aa,bb)
            if n==6 and any(t==6 for t,s in part):
                if not ((6,0) in part and F(a)+F(b)==2):continue
            rows.append(bound(n,a,b))
        print('MAXIMA',n,*(max(row[i] for row in rows) for i in range(6)))
