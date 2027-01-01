"""Prepare exact normal coordinates data for cone-angle polygons with disk complement."""
import json,sys,itertools
from one_pentagon_linear import spans,DIR
def input_data(data):
 cuts,sw,rec,cs,L,d=data;rows,row,sites,nx,pv=spans(cuts); adj=[[] for i in range(20)];LH={}
 for r,(i,j,s) in enumerate(rec):
  for e in (0,1):
   v=(i,nx[i])[e];w=(j,nx[j])[e^s];h=2*r+e
   adj[v].append((h,w,1));adj[w].append((h,v,-1));LH[h]=(v,w)
 faces=[];un=set(range(20))
 while un:
  k=min(un);path=[];h0=-1
  while k in un:
   un.remove(k);h,j,s=next(u for u in adj[k] if u[0]!=h0)
   path.append((k,h,s));k=j;h0=h
  faces.append(path)
 assert sorted(len(P) for P in faces)==[2,2,4,4,4,4]
 return faces
def export(data):
 rec=data[2];rows,row,site,nx,pv=spans(data[0]);faces=input_data(data)
 print(10,6)
 for r,(i,j,s) in enumerate(rec):
  ka,ea=DIR[row[i]];kb,eb=DIR[row[j]];k=(kb-ka+4*s)%8;e=eb-ea
  assert (k-7*e)%2==0
  print(int(i>=10),int(j>=10),e,((k-7*e)//2)%4)
 for face in faces:print(len(face),*sum(([site, h//2,h%2,sig] for site,h,sig in face),[]))
if __name__=='__main__':
 d=list(map(json.loads,open('one_pent_rims.jsonl')));export(d[int(sys.argv[1])-1])
if __name__=='__main__':
 dat=d[int(sys.argv[1])-1];from one_pentagon_exact_geometry import marked
 X,nx,*unused=marked(dat);p=113;rt2=51;a=45
 zeta=next(k for k in range(1,p) if pow(k,4,p)==p-1 and (k+pow(k,-1,p))%p==rt2);ii=pow(zeta,2,p);z=(rt2-1)*(1+ii*a)%p;u=pow(zeta,7,p)*z%p
 def ev(k):return sum(v*pow(a,j,p) for j,v in enumerate(k))%p
 def cp(x):return (ev(x[0])+ii*ev(x[1]))%p
 rows,row,si,nx,pv=spans(dat[0]);Y=[]
 for i,j,s in dat[2]:
  k,e=DIR[row[i]];l,f=DIR[row[j]];A=pow(zeta,l+4*s-k,p)*pow(z,f-e,p)%p
  Y.append((cp(X[nx[j] if s else j])-A*cp(X[i]))%p)
 print(ii,u,*Y)
