from itertools import product
from collections import Counter

def comps(n):
    if n==0: yield ()
    for a in (1,2):
        if n>=a:
            for r in comps(n-a): yield (a,)+r

def words(n,T):
    opts=[(c,L) for c in ((0,) if T else (0,1,2)) for b in range(5-c) for L in comps(b) if not T or L]
    def rec(w,left):
        if len(w)==n:
            p=sum(c+sum(L) for c,L in w)
            if p<2 or sum(c>0 for c,L in w)+sum(len(L) for c,L in w)<2 or not any(L for c,L in w):return
            # rotate and reflect; reflect changes initial corners to following corners
            refl=tuple((w[(-i)%n][0],tuple(reversed(w[(-i-1)%n][1]))) for i in range(n))
            if w!=min([w[i:]+w[:i] for i in range(n)]+[refl[i:]+refl[:i] for i in range(n)]):return
            yield w
        else:
            for c,L in opts:
                b=c+sum(L)
                if b<=left:yield from rec(w+((c,L),),left-b)
    yield from rec((),4)

def base(w,T):
    p=[]; rows=[]; tips=[]
    for i,(c,L) in enumerate(w):
        tips.append(len(p));p.append((c,2 if T else 3));rows.append(i if T else i+3)
        for a in L:p.append((a,6));rows.append(i if T else i+3)
    n=len(p);junc=[i for i,(c,A) in enumerate(p) if c]
    # enumerate owner color of maximal exterior arcs between true junctions
    # for corner owners: at p=2 all 3, p=1 both neighboring owners, otherwise one
    for col in product(range(3),repeat=len(junc)):
        if any(col[i]==col[i-1] for i in range(len(col))):continue
        ow=[]
        for i in tips:
            j=max((k for k,x in enumerate(junc) if x<=i),default=len(junc)-1)
            if p[i][0]==2:ow.append({0,1,2})
            elif p[i][0]==1:ow.append({col[j],col[j-1]})
            else:ow.append({col[j]})
        if T and len(set(next(iter(o)) for o in ow))!=3:continue
        if not T and (ow[0]&ow[2] or ow[1]&ow[3]):continue
        break
    else:return
    sign=1 if T else -1
    q=4-sum(c for c,A in p)
    deg=[c+1 for c,A in p]+[3]*q
    charge=[sign*(A-6*(c+1)) for c,A in p]+[-6*sign]*q
    leaf=[(i,(i+1)%n,rows[i],1,0 if T else 1) for i in range(n)]
    return deg,charge,leaf,q,len(p),p

def models(maxpass=2):
    T=[(w,b) for w in words(3,True) if (b:=base(w,True))]
    S=[(w,b) for w in words(4,False) if (b:=base(w,False))]
    print('T,S profiles',len(T),len(S),file=__import__('sys').stderr)
    seen=set()
    for wt,t in T:
      for ws,s in S:
        dt,ct,lt,qt,nt,pt=t;ds,cs,ls,qs,ns,ps=s
        off=len(dt); d=dt+ds;c=ct+cs;l=lt+[(i+off,j+off,r,sg,g) for i,j,r,sg,g in ls]; side=[0]*off+[1]*len(ds)
        for ft in range(min(qt,maxpass)+1):
          for fs in range(min(qs,maxpass-ft)+1):
            f=ft+fs
            if f==0 and len(l)%2:continue
            if f and not any(nt+2*qt-ft-2*rt==ns+2*qs-fs-2*rs for rt in range(qt-ft+1) for rs in range(qs-fs+1)):continue
            if f==2 and qt+qs==2 and not any(a==2 for a,A in pt+ps):continue
            passes=list(range(nt,nt+ft))+list(range(off+ns,off+ns+fs));d0=d[:]
            for x in passes:d0[x]=2
            runs=[[(x,) for x in passes]]
            if f==2 and side[passes[0]]==side[passes[1]]:runs.append([tuple(passes)])
            for rr in runs:
              def extend(k,deg,ch,ss,ll):
                if k==len(rr):
                    if len(ll)%2:return
                    # distinct unordered leaf chords, tagged site id; actual straight leaves
                    if len({tuple(sorted((i,j))) for i,j,*_ in ll})!=len(ll):return
                    cnt=Counter(v for i,j,*_ in ll for v in (i,j))
                    if any(cnt[i]%2 or cnt[i]>2*di for i,di in enumerate(deg)):return
                    key=(tuple(deg),tuple(ch),tuple(ll))
                    if key not in seen:seen.add(key);yield (f,deg,ch,ll)
                    return
                run=rr[k]; pside=side[run[0]]; n=len(deg)
                aopts=[i for i in range(n) if ss[i]==pside and deg[i]>=2 and i not in run]+[n]
                for a in aopts:
                    d1=deg+([2] if a==n else []);c1=ch+([0] if a==n else []);s1=ss+([pside] if a==n else [])
                    bopts=[i for i in range(len(d1)) if s1[i]==pside and d1[i]>=2 and i not in run and i>a]+[len(d1)]
                    for b in bopts:
                        d2=d1+([2] if b==len(d1) else []);c2=c1+([0] if b==len(d1) else []);s2=s1+([pside] if b==len(d1) else [])
                        if b==a:continue
                        for rrun in ([run,tuple(reversed(run))] if len(run)==2 else [run]):
                            # global sign of run arbitrary; fix first stopping side to +; if two, second can stop on either
                            for flags in ([ (0,), ] if len(run)==1 else [(0,0),(0,1)]):
                                x=[a]+[v for v,u in zip(rrun,flags) if u==0]+[b]
                                y=[b]+[v for v,u in reversed(list(zip(rrun,flags))) if u==1]+[a]
                                nl=[(i,j,7+k,1,2+k) for i,j in zip(x,x[1:])]+[(i,j,7+k,-1,2+k) for i,j in zip(y,y[1:])]
                                yield from extend(k+1,d2,c2,s2,ll+nl)
              yield from extend(0,d0,c,side,l)

if __name__=='__main__':
    import sys
    n=int(sys.argv[1]) if len(sys.argv)>1 else 2
    cnt=Counter()
    for f,d,c,l in models(n):
        cnt[f]+=1
        print(f,len(d),len(l),max(r for i,j,r,s,g in l)+1)
        print(*d);print(*c)
        for e in l:print(*e)
    print('counts',cnt,file=sys.stderr)
