from motion_pool import *

def rot(a):return np.array([[cos(a),-sin(a)],[sin(a),cos(a)]])
def ccw(p):
 return p if np.sum(p[:,0]*np.roll(p[:,1],-1)-p[:,1]*np.roll(p[:,0],-1))>0 else p[::-1]
def base():
 h=sqrt(3)/2;b=1+h;d=2*b;t=sqrt(-2+4*sqrt(3)/3);u=np.array([0,d]);v=np.array([h*d,b]);s=-(u+v)/2
 H=np.array([[2,t],[1-h*t,2*h+t/2],[-1-h*t,2*h-t/2],[-2,-t],[-1+h*t,-2*h-t/2],[1+h*t,-2*h+t/2]])
 e=h+.5;D=ccw(np.array([[-.5,b],[.5,b],[e,e],[b,.5],[b,-.5],[e,-e],[.5,-b],[-.5,-b],[-e,-e],[-b,-.5],[-b,.5],[-e,e]]))
 HG=ccw(np.array([H[1],u+H[5],v+H[3]]));DG=ccw(np.array([[.5,b],[e,b+.5],[e,b-.5]]));G=[(np.eye(2),-l-s) for l in (np.zeros(2),v,u,u+v)]
 J=rot(pi/2)
 for p,q in [(DG+s,HG-u-v-s),(u+v-DG+s,-HG-s)]:
  a=p[1]-p[0];c=q[1]-q[0];M=np.column_stack([c,J@c])@np.column_stack([a,J@a]).T;G.append((M,q[0]-M@p[0]))
 return H,D,G

def symgroup(n,theta):
 F=rot(theta)@np.diag([1,-1])@rot(-theta)
 return [rot(2*pi*j/n)@M for j in range(n) for M in [np.eye(2),F]]
def run():
 H,D,G=base();p,q=Polygon(H),Polygon(D);A,B=samples(H,8),samples(D,8);gs=symgroup(6,np.arctan2(H[0,1],H[0,0]));gt=symgroup(12,np.arctan2(D[0,1],D[0,0]));mp={}
 for M,z in G:
  for S in gs:
   for T in gt:
    N=T@M@S.T;w=T@z;mp[tuple(np.round(np.r_[N.ravel(),w],8))]=(N,w)
 ms=list(mp.values());masks=[];areas=[]
 for M,z in ms:
  masks.append(np.r_[inside(D,A@M.T+z),inside(H,(B-z)@M)]);areas.append(p.intersection(tf(q,M.T,-M.T@z)).area)
 C=csc_matrix(np.array(masks,dtype=float).T);K=len(ms);print('pool',K,'samples',len(A),len(B),flush=True);rng=np.random.default_rng(303);cuts=[];results=[]
 for j in range(12):
  mat=vstack([C,np.ones((1,K)),*cuts],format='csc');lo=np.r_[np.ones(C.shape[0]),5,np.full(len(cuts),-np.inf)];hi=np.r_[np.full(C.shape[0],np.inf),5,np.full(len(cuts),4)];cost=np.array(areas)/p.area+rng.uniform(0,.12,K)
  opt=milp(cost,integrality=np.ones(K),bounds=Bounds(0,1),constraints=LinearConstraint(mat,lo,hi),options={'time_limit':1.5,'mip_rel_gap':.1})
  if opt.x is None:print('no tuple',j,opt.status,flush=True);break
  ids=np.flatnonzero(opt.x>.5);row=np.zeros(K);row[ids]=1;cuts.append(csc_matrix(row.reshape(1,-1)))
  if len(ids)!=5 or not np.all(np.asarray(C[:,ids].sum(axis=1)).ravel()>=1):continue
  motions=[ms[i] for i in ids]
  try:state,it,v,ds=propagate(p,q,motions)
  except Exception as e:state,it,v,ds='geometry_error',0,0,None
  rec=dict(state=state,iteration=it,metric=v,moves=[[M.tolist(),z.tolist()] for M,z in motions],status=int(opt.status));results.append(rec);print(j,state,it,v,flush=True)
  if ds is not None:rec['pieces']=[list(d.exterior.coords) for d in ds];break
 return dict(pool=K,samples=[len(A),len(B)],results=results)
if __name__=='__main__':open('symmetry-pool-results.json','w').write(json.dumps(run(),indent=2))
