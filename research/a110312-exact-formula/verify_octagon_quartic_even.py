N=8
def rol(k,j):
 j%=4;return (((k&15)<<j | (k&15)>>(4-j))&15) + (((((k>>4)<<j | (k>>4)>>(4-j))&15))<<4)
def mm(a,b):
 res=0
 for j in range(4):
  if b>>j&1:res^=rol(a,j)
  if b>>(4+j)&1:res^=(rol(a,j)&15)<<4
 return res
def cc(x):return (x&0x55)^((x&0x22)<<2)^((x&0x88)>>2)
one,s=1,16
Z=2
z=0xeb
assert mm(z,z)==1 and cc(z)==z
def res(tp,r,q):return rol(mm([1,16,17][tp],z if q%2 else 1),r)


# f(e_i,e_j) for 0<=j<=i<8, j runs fastest.
F=0x504281080
S=(0x0c0c0c0c,0xf0aaf0aa,0x560c560c)
linbits=(0xa0,0x30,0xa0)
def f(v,w):
 return sum((v>>i&1)*(w>>j&1)*(F>>(i*(i+1)//2+j)&1)
            for i in range(8) for j in range(i+1))%2
def mul(X,Y):
 v,b=X;w,d=Y
 return v^w,b^d^f(v,w)
def lift(tp,r,q):
 return res(tp,r,q),S[tp]>>(4*(r%8)+q%4)&1
def word(L):
 from functools import reduce
 return reduce(mul,L,(0,0))
def parity(x):return x.bit_count()%2
def main():
 for u,(b,k,d) in enumerate([(2,0,1),(0,1,1),(0,0,-1)]):
  mu=res(0,b,k)
  def g(x):return mm(mu,cc(x) if d<0 else x)
  def delta(x,y):return f(g(x),g(y))^f(x,y)
  def corr(x):
   return parity(linbits[u]&x)^sum(delta(1<<i,1<<j) for i in range(8) for j in range(i+1,8) if (x>>i)&(x>>j)&1)%2
  for i in range(8):
   for j in range(8):
    assert delta(1<<i,1<<j)==delta(1<<j,1<<i)
    if i==j:assert delta(1<<i,1<<j)==0
  for tp in range(3):
   for r in range(8):
    for q in range(4):
     v,x=lift(tp,r,q)
     assert mul((v,x),lift(tp,r+4,q))==(0,0)
     assert (g(v),x^corr(v))==lift(tp,b+d*r,k+d*q)
 print("three lifted automorphisms: OK; reversed arrows are inverses")
 H=word([lift(0,j,0) for j in range(8)])
 assert H[0]==0
 print("H:",H)
 for j in (1,2):
  for f0 in (0,1):
   for f1 in (0,1):
    S0=[]
    for t in range(4):
     if t in (0,j):
      a=f0 if t==0 else f1
      S0.extend(lift(L,2*t,0) for L in ((0,2) if not a else (2,0)))
     else:S0.append(lift(1,2*t,0))
    sq=word(S0)
    assert sq==(0,1^H[1]),(j,f0,f1,sq)
 print("all 8 square split orders give opposite central value")
if __name__=="__main__":
 if not __debug__:raise SystemExit("run without -O")
 main()
