from itertools import product
from functools import lru_cache
from collections import Counter
# Y main tree; P S-leaf path; C optional root cycle; X/Z other ordinary cycles.
# q always Y; c0,c1 Y, c2,c3 P. u,v are T simple roots.
def cases():
    # Y has 3 S nodes and no extra T root, or 4 S nodes and one extra T root.
    for f,r in [('Y','P'),('P','Y'),('Y','C'),('C','Y')]:
        if 'C' in (f,r):
            for u,v in [('P','C'),('C','P')]:yield u,v,r,f
        else:yield 'P','P',r,f
    for u,v in [('Y','P'),('P','Y')]:yield u,v,'Y','Y'

def terms(u,v,r,f,x,y):
    # (startcolor, endcolor, row, direction class, angle offset, placement)
    # long x->y ; the shorts f->x and y->f, opposite outward normal.
    return [('Y','Y',0,0,9,0),('Y','Y',0,0,9,0),('Y',u,1,0,1,0),(u,'Y',1,0,1,0),('Y',v,2,0,5,0),(v,'Y',2,0,5,0),
    ('Y','Y',3,1,0,1),('Y','P',4,1,3,1),('P',r,5,1,6,1),(r,'P',5,1,6,1),('P','Y',6,1,9,1), (x,y,7,2,0,1),(f,x,7,2,6,1),(y,f,7,2,6,1)]

def match(ts,left):
    if not left:yield ();return
    i,*rest=left
    for j in rest:
        if sorted(ts[i][:2])!=sorted(ts[j][:2]):continue
        for m in match(ts,[k for k in rest if k!=j]):yield ((i,j),)+m

@lru_cache(None)
def length(rows):
    # rows of endpoints with signs; branch y_7 arbitrary, outer P positive.
    for z in (-1,0,1):
        for P in range(128):
            yp=[1 if (P>>i)&1 else 0 for i in range(7)]+[z]
            # force negatives next to + boundary or + signed branch.
            for u,a,v,b in rows:
                if u==7 and v==7:continue
                if u==7:
                    if a*z==1:
                        if yp[v]==1:break
                        yp[v]=-1
                elif v==7:
                    if b*z==1:
                        if yp[u]==1:break
                        yp[u]=-1
                else:
                    if yp[u]==1:
                        if yp[v]==1:break
                        yp[v]=-1
                    if yp[v]==1:
                        if yp[u]==1:break
                        yp[u]=-1
            else:
                c=[a*yp[u]+b*yp[v] for u,a,v,b in rows]
                if max(c)>0:continue
                s=8*sum(yp[:3])+5*sum(yp[3:7]);
                if s>0 or (s==0 and min(c)<0):return False
    return True

# The two boundary flags at an actual vertex have the same vertex ID.
IDS=[('t0','q'),('q','t1'),('t1','u'),('u','t2'),('t2','v'),('v','t0'),('c0','c1'),('c1','c2'),('c2','r'),('r','c3'),('c3','c0'),('x','y'),('f','x'),('y','f')]
def role_options(ts,m):
    for i,j in m:
        a,b=ts[i][:2];c,d=ts[j][:2];eta=1 if ts[i][5]!=ts[j][5] else -1
        yield tuple(e*eta for e,ok in [(1,(a,b)==(c,d)),(-1,(a,b)==(d,c))] if ok and all(not (ts[i][k] in ('Y','P') and IDS[i][k]==IDS[j][k if e==1 else 1-k]) for k in (0,1)))

def normal(ts,m,ds):
    # Compute exact rational angles in T frame when connected; otherwise anchor arbitrary frame.
    # For each group choose anchor maps recursively from actual matching paths.
    ed=[(ts[i][3],ts[i][4],ts[j][3],ts[j][4],d,0 if ts[i][5]!=ts[j][5] else 6) for (i,j),d in zip(m,ds)]
    # include inverse orientation: same signs as d^{-1}=d, eta unchanged
    sg={};off={};comp={}
    for g in range(3):
        if g in sg:continue
        sg[g]=1;off[g]=0;comp[g]=g
        change=True
        while change:
            change=False
            for x,a,y,b,d,e in ed+[(y,b,x,a,d,e) for x,a,y,b,d,e in ed]:
                if x in sg and y not in sg:
                    sg[y]=d*sg[x];off[y]=(off[x]+sg[x]*a+e-sg[y]*b)%12;comp[y]=g;change=True
    rel=[(comp[x],(off[x]+sg[x]*a)%12,(off[y]+sg[y]*b+e)%12,sg[x]*sg[y]*d) for x,a,y,b,d,e in ed]
    # mixed finite: in T component any relevant reflection impossible. For other components allow.
    finite=all(g!=0 or d==1 for g,a,b,d in rel)
    # infinite or R=I: preserving rational transport identity even in nonT component.
    infinite=all(a==b for g,a,b,d in rel if d==1)
    if infinite:
        for g in set(comp.values()):
            ax={(a+b)%12 for h,a,b,d in rel if h==g and d==-1}
            if len(ax)>1 or (g==0 and not ax<={0,4,8}):infinite=False
    return finite,infinite

def main():
    st=Counter();res=[]
    for u,v,r,f in cases():
        colors=['Y','P']+(['C'] if 'C' in (u,v,r,f) else [])+['X','Z']
        for x,y in product(colors,repeat=2):
            if x=='Z' or (y=='Z' and x!='X'):continue # relabel pure cycles
            ts=terms(u,v,r,f,x,y)
            for m in match(ts,list(range(14))):
                st['color']+=1
                # if the two full lateral square sides pair, their P trace
                # is the entire simple c2--c3 path; it contains exactly one
                # T perpendicular root (two would cross), and no S divide.
                if (7,10) in m and (sum(c=='P' for c in (u,v))!=1 or 'P' in (r,f)):continue
                st['path']+=1
                rows=tuple(sorted(tuple(sorted(((ts[i][2],-1 if i>=12 else 1),(ts[j][2],-1 if j>=12 else 1)))) for i,j in m))
                if not length(tuple((u,a,v,b) for (u,a),(v,b) in rows)):continue
                st['length']+=1
                for ds in product(*role_options(ts,m)):
                    st['signed']+=1
                    fin,inf=normal(ts,m,ds)
                    if fin:st['finite']+=1
                    if inf:st['infinite']+=1
                    if fin or inf:res.append((u,v,r,f,x,y,m,ds,fin,inf))
    print(st,'survivors',len(res),'cache',length.cache_info())
    for z in res[:10]:print(z)
if __name__=='__main__':main()
