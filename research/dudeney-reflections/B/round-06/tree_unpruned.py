from flat import *
from itertools import permutations
from collections import defaultdict,deque

def skeletons():
    leaves=['t0','t1','t2'];ss=['c0','c1','r','f'];tt=['u','v']
    for a in permutations(ss,3):
        if not {'c0','c1'}<=set(a):continue
        rem=next(x for x in ss if x not in a);Y=[[t,m,'q'] for t,m in zip(leaves,a)]
        for p,w in permutations(tt):
            yield Y,[['c2',p,rem,w,'c3']],[]
            yield Y,[['c2',p,'c3']],[[w,rem,w]]
    for p,w in permutations(tt):
        for i in range(3):
            for a in permutations(ss):
                Y=[];k=0
                for j,t in enumerate(leaves):
                    if i==j:Y.append([t,a[k],p,a[k+1],'q']);k+=2
                    else:Y.append([t,a[k],'q']);k+=1
                if any('c0' in z and 'c1' in z for z in Y):continue
                yield Y,[['c2',w,'c3']],[]
def check_angles(paths):
    qs=[]
    for p in paths:
        x=2 if p[0].startswith('t') else 3
        for j,v in enumerate(p[1:]):
            if not 0<x<6:return False
            if j==len(p)-2:
                if v=='q':qs.append(x)
                elif v=='c3' and x!=3:return False
            else:x=(3 if v in ('c0','c1') else 6)-x
    return sum(qs)==6

def make_skeletons():
    out=defaultdict(list)
    for Y,P,C in skeletons():
        if not check_angles(Y+P):continue
        colors={v:c for c,ps in [('Y',Y),('P',P),('C',C)] for p in ps for v in p}
        es={c:tuple((a,b) for p in ps for a,b in zip(p,p[1:])) for c,ps in [('Y',Y),('P',P)]}
        out[tuple(colors[k] for k in ['u','v','r','f'])].append(es)
    assert sum(map(len,out.values()))==168
    return out

def positions(es,c):
    if c not in ('Y','P'):return [None]
    vs={v for e in es[c] for v in e}
    # mark at existing S root or split corner, or ordinary interior of compressed edge.
    return list(sorted(vs&{'c0','c1','r'}))+list(range(len(es[c])))

def expand(es,cx,cy,x,y,reverse):
    expanded={};rename={}
    for c,edges in es.items():
        g=[]
        for k,(u,v) in enumerate(edges):
            mid=[n for n,co,p in [('x',cx,x),('y',cy,y)] if co==c and p==k]
            if reverse:mid=mid[::-1]
            seq=[u]+mid+[v];g.extend(zip(seq,seq[1:]))
        expanded[c]=g
    for n,p in [('x',x),('y',y)]:
        if isinstance(p,str):rename[n]=p
    return expanded,rename

def path(edges,x,y):
    if x==y:return None
    adj=defaultdict(list)
    for i,(a,b) in enumerate(edges):adj[a].append((b,i));adj[b].append((a,i))
    Q=deque([(x,())]);seen={x}
    while Q:
        a,p=Q.popleft()
        if a==y:return p
        for b,i in adj[a]:
            if b not in seen:seen.add(b);Q.append((b,p+(i,)))
    return None

def trace_test(es,rename,ts,m,ds):
    use={c:[0]*len(edges) for c,edges in es.items()};depart=[]
    for (i,j),d in zip(m,ds):
        eta=1 if ts[i][5]!=ts[j][5] else -1;e=d*eta
        for k in (0,1):
            l=k if e==1 else 1-k;c=ts[i][k]
            if c not in es:continue
            a,b=IDS[i][k],IDS[j][l];a,b=rename.get(a,a),rename.get(b,b)
            p=path(es[c],a,b)
            if p is None:return False
            for h in p:
                use[c][h]+=1
                if use[c][h]>2:return False
            if a=='q':depart.append(p[0])
            if b=='q':depart.append(p[-1])
    if len(depart)!=2 or depart[0]==depart[1]:return False
    return all(all(n==2 for n in v) for v in use.values())

def main():
    sk=make_skeletons();st=Counter();res=[]
    for u,v,r,f in cases():
        colors=['Y','P']+(['C'] if 'C' in (u,v,r,f) else [])+['X','Z']
        for x,y in product(colors,repeat=2):
            if x=='Z' or (y=='Z' and x!='X'):continue
            ts=terms(u,v,r,f,x,y)
            for m in match(ts,list(range(14))):
                rows=tuple(sorted(tuple(sorted(((ts[i][2],-1 if i>=12 else 1),(ts[j][2],-1 if j>=12 else 1)))) for i,j in m))
                if not length(tuple((u,a,v,b) for (u,a),(v,b) in rows)):continue
                for ds in product(*role_options(ts,m)):
                    fin,inf=normal(ts,m,ds)
                    if not (fin or inf):continue
                    st['signed']+=1;ok=False
                    for es in sk[u,v,r,f]:
                        for px,py in product(positions(es,x),positions(es,y)):
                            if isinstance(px,str) and px==py:continue
                            for rev in (False,True) if isinstance(px,int) and px==py and x==y else (False,):
                                ex,ren=expand(es,x,y,px,py,rev);st['tree_test']+=1
                                if trace_test(ex,ren,ts,m,ds):
                                    ok=True;st['tree_pass']+=1
                                    res.append((u,v,r,f,x,y,m,ds,fin,inf,es,px,py,rev))
                    if ok:st['surviving_signed']+=1
    print(st)
    for r in res[:20]:print(r)
    return res
if __name__=='__main__':main()
