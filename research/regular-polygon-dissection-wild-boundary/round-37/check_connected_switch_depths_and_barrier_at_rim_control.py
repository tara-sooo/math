"""Whole connected folded-rim frontiers at the all-interior seven-step control.
Use next to check_seven_coherent_rim_steps_control.py, standard Python only.
An exact upper relaxation is distinguished from a constructive inner certificate.
"""
from check_seven_coherent_rim_steps_control import D,I,F,V,Q,P,Y,move,guards,sub,lerp,ratio
import itertools
owners=((0,1,2),(0,0,1,2))
def merge(C):  # ordinary components of a plain closed subset of a parameter segment
  A=[]
  for a,b in sorted(C):
    if A and A[-1][1]>=a:A[-1]=(A[-1][0],max(b,A[-1][1]))
    else:A.append((a,b))
  return A
def maximal(C): # do NOT merge alternatives that merely overlap
  A=[];r=None
  for a,b in sorted(set(C),key=lambda v:(v[0],-v[1])):
    if r is None or b>r:A.append((a,b));r=b
  return A
def pairunion(A,B):
  return maximal(A+B+[(min(a,c),max(b,d)) for a,b in A for c,d in B if max(a,c)<=min(b,d)])
def clipword(tag,H,dep,beta,depthco,upper=False):
  mm=len(H);ww={}
  def edge(t,a,b,L,R,w,i):
    aa=move(t,i,a);bb=move(t,i,b);l,u=L,R;dd=len(w)+1
    for m,n in zip(guards(1-t,aa),guards(1-t,bb)):
      v=(m.b if upper else m.a)-dd*beta*D
      z=(n.b if upper else n.a)-dd*beta*D
      if v<0 and z<0:return
      if v<0:l=max(l,F(-v,z-v))
      if z<0:u=min(u,F(v,v-z))
      if l>u:return
    W=w+(i,);ww.setdefault(W,[]).extend((j*mm+e+l,j*mm+e+u) for j in (-1,0,1))
    if dd<dep:
      for k in range(3):
        if k!=i:edge(1-t,aa,bb,l,u,W,k)
  for e in range(mm):
    for i in range(3):edge(tag,H[e],H[(e+1)%mm],F(0),F(1),(),i)
  dom={w:merge(parts) for w,parts in ww.items()}
  def win(w):
    if w not in dom:return []
    if len(w)==dep:return dom[w]
    j,k=(i for i in range(3) if i!=w[-1])
    bb=(pairunion(win(w+(j,)),win(w+(k,))) if len(w)<=depthco else merge(win(w+(j,))+win(w+(k,))))
    # All descendants already satisfied all earlier host guards along the whole root parameter
    return bb
  return [win((i,)) for i in range(3)]
def solve(tag,win):
  m=len(P[tag]);ids=[[j for j,f in enumerate(owners[tag]) if f==i] for i in range(3)]
  poss=[[iv for iv in win[i] if iv[0]<=min(ids[i]) and max(ids[i])<=iv[1]] for i in range(3)]
  for A in itertools.product(*poss):
    sw=[]
    for i in range(3):
      j=(i+1)%3;u,v=A[j];a,b=A[i];k=max(ids[i]);sh=m if j==0 else 0
      low=max(a,u+sh,k);hi=min(b,v+sh,k+1)
      if low>hi:break
      sw.append((low,hi))
    else:return sw
  return None

wanted=((6,5,True,True),(7,1,True,True),(7,2,True,True),(7,3,False,True),(7,6,False,True))
for dep,co,okS,okQ in wanted:
    for tag,ok in enumerate((okS,okQ)):
        # Strict inner guards prove an actual word allocation when positive.
        # The negative verdict uses upper interval guards with extra slack.
        if ok:ans=solve(tag,clipword(tag,P[tag],dep,F(1,100000),co));assert ans is not None
        else:ans=solve(tag,clipword(tag,P[tag],dep,F(-1,10**6),co,True));assert ans is None
        print('steps',dep,'connected split levels',co,'tag',tag,'OK' if ok else 'NO')

# No straight subarc can stop on the true rim at steps 1 through 6.
mins=D
def away(tag,a,b,dep,last):
    global mins
    for i in range(3):
        if i==last:continue
        aa,bb=move(tag,i,a),move(tag,i,b)
        for x,y in zip(guards(1-tag,aa),guards(1-tag,bb)):
            mins=min(mins,max(x.a,-x.b,y.a,-y.b))
        if dep<6:away(1-tag,aa,bb,dep+1,i)
for tag,H in enumerate(P):
    for e,a in enumerate(H):away(tag,a,H[(e+1)%len(H)],1,-1)
assert mins>0
print('line noncoincidence, lower numerator / 10^12:',mins)
# Each *geometric* inverse square already misses the whole opposite triangle side.
for i in range(3):
    a,b=[move(0,i,V[k]) for k in range(3) if k!=i];l,u=F(0),F(1)
    for x,y in zip(guards(1,a),guards(1,b)):
        v=x.b+D//10**6;w=y.b+D//10**6
        if min(v,w)>=0:continue
        if max(v,w)<0:l,u=F(1),F(0);break
        if v<0:l=max(l,F(-v,w-v))
        else:u=min(u,F(v,v-w))
    assert l>u
print('all three opposite closed sides missed, even with outward slack 10^-6')
# Actual two-packet crossing is forced, regardless of the six switches.
qa,qb,qc,_=Q;half=(I(1),ratio(1,2))
for i in (0,2):
    a=guards(0,move(1,i,half));b=guards(0,move(1,i,qc))
    assert any(max(x.b,y.b)<-D//1000 for x,y in zip(a,b))
p,q=move(1,0,qa),move(1,0,qb);v,w=move(1,1,qc),move(1,1,half)
def det(x,y):return x[0]*y[1]-x[1]*y[0]
def sign(x):
    assert x.a>D//1000 or x.b< -D//1000
    return 1 if x.a>0 else -1
assert sign(det(sub(q,p),sub(v,p)))!=sign(det(sub(q,p),sub(w,p)))
assert sign(det(sub(w,v),sub(p,v)))!=sign(det(sub(w,v),sub(q,v)))
print('forced reverse full side crossed through its interior')
