'use strict';
// Exact-enclosure search for any one nontangent triangle apex on the square rim.
// The other two apexes may both be interior. Node.js, no dependencies.
// Default: all 8 determinant signs; optionally provide the first sign as 1 or -1.
const D=2**20, K=[[0,0],[D,0],[D,D],[0,D]],sgs=[1,-1];const BI=BigInt, DD=BI(D);
function isqrt(n){let a=n,b=(n+1n)>>1n;while(b<a){a=b;b=(b+n/b)>>1n;}return a;}
const P=Number(isqrt(3n*DD**2n)),L=Number(isqrt(isqrt(16n*DD**4n/3n))),H=Number(isqrt(isqrt(3n*DD**4n)));
const V=[[0,0],[L,0],[Math.floor(L/2),H]],angV=[30,150,270],center=[Math.floor(L/2),Math.floor(H/3)];
const floor=Math.floor, min=Math.min,max=Math.max,abs=Math.abs,cos30=[D,floor(P/2),D/2,0,-D/2,-floor(P/2),-D,-floor(P/2),-D/2,0,D/2,floor(P/2)];
const cosAt=t=>cos30[((t/30)%12+12)%12],uvs=new Map;
function rot(t,u){if(u===undefined)return [cosAt(t),cosAt(90-t)];let a=uvs.get(u);
 if(!a){const v=BI(u),den=DD*DD+v*v;a=[Number((DD*DD-v*v)*DD/den),Number(2n*v*DD*DD/den)];uvs.set(u,a);}
 let [c,s]=a;for(let j=((t/90)%4+4)%4;j-->0;)[c,s]=[-s,c];return [c,s];}
function rim(e,x){switch(e){case 0:return [x,0];case 1:return [D,x];case 2:return [D-x,D];case 3:return [0,D-x];}}
function map(i,e,x,sign,dir,u=undefined){
 const p=rim(e,x),[c,s]=rot(90*e+(u===undefined?(dir?150:30):90)-sign*angV[i],u);
 return [...V[i],...p,c,s,sign];
}
function fw(z,x,y){x-=z[0]; y=(y-z[1])*z[6];return [z[2]+floor((z[4]*x-z[5]*y)/D),z[3]+floor((z[5]*x+z[4]*y)/D)];}
function iv(z,x,y){x-=z[2]; y-=z[3];return [z[0]+floor((z[4]*x+z[5]*y)/D),z[1]+z[6]*floor((z[4]*y-z[5]*x)/D)];}
function tri(x,y){return min(y,(P*x-D*y)/(2*D),(P*(L-x)-D*y)/(2*D));}
function sq(x,y){return min(x,D-x,y,D-y);}
function probes(N){let a=[[],[]],edges=[];function add(i,x,y){x=floor(x);y=floor(y);if((i===0?tri:sq)(x,y)>32)a[i].push([x,y]);}
 for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)for(let m=1;m<N;m++){let x=floor((V[i][0]*m+V[j][0]*(N-m))/N),y=floor((V[i][1]*m+V[j][1]*(N-m))/N);edges.push([x,y,i,j]);}
 for(let m=0;m<=N;m++){let u=floor(D/512+(D-2*(D/512))*m/N),w=D/512;for(let [x,y] of [[u,w],[u,D-w],[w,u],[D-w,u]])add(1,x,y);}
 for(let i=0;i<=N;i++)for(let j=0;j<=N-i;j++){let k=N-i-j,x=(V[0][0]*i+V[1][0]*j+V[2][0]*k)/N,y=(V[0][1]*i+V[1][1]*j+V[2][1]*k)/N;add(0,x+(center[0]-x)/256,y+(center[1]-y)/256);}
 for(let i=1;i<=N;i++)for(let j=1;j<=N;j++)add(1,i*D/N,j*D/N);
 return {a,edges};}
let G0=probes(8),G1=probes(16),G2=probes(32),G3=probes(64);

const cvcache=new Map,skcache=new Map;
function cvCacheGet(u){if(cvcache.has(u))return cvcache.get(u);
 let U=BI(u),Z=DD*DD-U*U,R=BI(P+1),B=2n*U*DD;
 let val=[u?Number(DD*Z/B):1e12,Number(DD*(DD*Z+R*B)/(R*Z-DD*B))];cvcache.set(u,val);return val;}
function sk(x){let p=skcache.get(x);if(p===undefined){p=Number(isqrt(BI(x)*(DD-BI(x))));skcache.set(x,p);}return p;}
const base=Array.from({length:3},()=>new Map);
function ch3(i,u,sign){
 let key=u*2+(sign===1?0:1),data=base[i].get(key);if(data)return data;
 let angle=(i===0?30:(i===1?210:90))-sign*angV[i];
 if(i===2)data=rot(angle,u);
 else{
 let [co,si]=rot(0,-u),ca=cosAt(angle),sa=cosAt(90-angle);
 data=[floor((ca*co-sa*si)/D),floor((sa*co+ca*si)/D)];
 }
 base[i].set(key,data);return data;
}
function ncut(cfg,lo,hi,k,G,deep,last=false){
 const r=lo.map((a,i)=>hi[i]-floor((a+hi[i])/2)),c=lo.map((a,i)=>hi[i]-r[i]),mx=D-lo[0]-lo[3];
 if((P+1)*mx<D*D+2*D*(sk(lo[1])+sk(lo[4])))return 1;
 let uhi=cvCacheGet(hi[2])[0],uhiL=cvCacheGet(hi[5])[0],ulo=cvCacheGet(lo[2])[1],uloL=cvCacheGet(lo[5])[1];
 const downR=lo[1]*uhi,downL=lo[4]*uhiL,upR=(D-hi[1])*ulo,upL=(D-hi[4])*uloL;
 if(downR+upL>mx*D||upR+downL>mx*D)return 1;
 if(hi[6]*D<lo[0]*D+downR||lo[6]*D>(D-lo[3])*D-upL)return 1;
 const T=[[...V[0],c[0],c[1],...ch3(0,c[2],cfg[0]),cfg[0]],
 [...V[1],D-c[3],D-c[4],...ch3(1,c[5],cfg[1]),cfg[1]],
 [...V[2],c[6],0,...ch3(2,c[7],cfg[2]),cfg[2]]];
 const E=[80+r[0]+r[1]+4*r[2],80+r[3]+r[4]+4*r[5],80+r[6]+4*r[7]];
 const F=[[],[]];
 for(let i=0;i<3;i++){let [vx,vy,bx,by,cc,ss,sg]=T[i],A=cc,B=-sg*ss,C=ss,M=sg*cc;
 F[0].push([A,B,C,M,D*bx-A*vx-B*vy,D*by-C*vx-M*vy]);
 F[1].push([A,C,B,M,D*vx-A*bx-C*by,D*vy-B*bx-M*by]);
 }
 function dst(side,i,x,y){let z=F[side][i],u=floor((z[0]*x+z[1]*y+z[4])/D),v=floor((z[2]*x+z[3]*y+z[5])/D);return side===0?sq(u,v):tri(u,v);}
 if(dst(1,0,D,0)<-E[0]||dst(1,0,D,D)<-E[0]||dst(1,1,0,0)<-E[1]||dst(1,1,0,D)<-E[1])return 2;
 let h=c[6];
 if(dst(1,0,h,0)<-E[0]-r[6]||dst(1,1,h,0)<-E[1]-r[6])return 2;
 for(let n=0;n<G.edges.length;n++){let q=G.edges[n],i=q[2],j=q[3];if(dst(0,i,q[0],q[1])<-E[i]&&dst(0,j,q[0],q[1])<-E[j])return 3;}
 function blk(side,i,x,y,err,n,seam){
  const z=F[side][i],u=floor((z[0]*x+z[1]*y+z[4])/D),v=floor((z[2]*x+z[3]*y+z[5])/D),ez=err+E[i]+64,ds=side===0?sq(u,v):tri(u,v);
  if(ds < -ez)return true;
  if(n===0)return false;
  const s1=1-side,j=(i+1)%3,l=(i+2)%3;
  if(seam){return ds>ez&&blk(s1,j,u,v,ez,n-1,true)&&blk(s1,l,u,v,ez,n-1,true);}
  const qs=F[s1];for(let m=0;m<3;m++)if(m!==i){
   const a=qs[m],uu=floor((a[0]*u+a[1]*v+a[4])/D),vv=floor((a[2]*u+a[3]*v+a[5])/D),ea=ez+E[m]+64;
   if((side===0?tri(uu,vv):sq(uu,vv))>ea&&blk(side,(m+1)%3,uu,vv,ea,n-1,false)&&blk(side,(m+2)%3,uu,vv,ea,n-1,false))return true;
  }
  return false;
 }
 if(k>=4){
  let nd=k<12?3:k<19?5:7,nn=k<12?4:k<18?8:16;
  for(let i=0;i<3;i++)if(blk(0,i,V[i][0],V[i][1],4,nd,true))return 3;
  if(blk(1,0,h,0,r[6]+4,nd,true)||blk(1,1,h,0,r[6]+4,nd,true))return 2;
  for(let n=0;n<=nn;n++){
   let t=n*D/nn;
   if(blk(1,0,D,t,0,nd,true)||blk(1,1,0,t,0,nd,true))return 2;
   if(blk(1,0,t,D,0,nd,true)&&blk(1,1,t,D,0,nd,true))return 2;
   if(blk(1,0,t,0,0,nd,true)&&(t>=hi[6]||blk(1,1,t,0,0,nd,true)))return 2;
   if(t<=lo[6]&&blk(1,1,t,0,0,nd,true))return 2;
  }
  for(let a of G0.edges)if(blk(0,a[2],a[0],a[1],4,nd,true)&&blk(0,a[3],a[0],a[1],4,nd,true))return 3;
 }
 if(deep>0){
  const nn=deep===1?8:16;
  for(let n=0;n<=nn;n++){let t=n*D/nn;
   if(blk(1,0,D,t,0,deep,false)||blk(1,1,0,t,0,deep,false))return 2;
   if(blk(1,0,t,0,0,deep,false)&&(t>=hi[6]||blk(1,1,t,0,0,deep,false)))return 2;
   if(t<=lo[6]&&blk(1,1,t,0,0,deep,false))return 2;
   if(blk(1,0,t,D,0,deep,false)&&blk(1,1,t,D,0,deep,false))return 2;
  }
  if(blk(1,0,h,0,r[6]+4,deep,false)||blk(1,1,h,0,r[6]+4,deep,false))return 2;
  for(let a of G.edges)if(blk(0,a[2],a[0],a[1],4,deep,false)&&blk(0,a[3],a[0],a[1],4,deep,false))return 3;
 }
 for(let side=0;side<2;side++){
  const g=G.a[side],zs=F[side];for(let m=0;m<g.length;m++){let q=g[m],x=q[0],y=q[1],missing=0,forced=0;
   for(let i=0;i<3;i++){
    const z=zs[i],u=floor((z[0]*x+z[1]*y+z[4])/D),v=floor((z[2]*x+z[3]*y+z[5])/D);
    const sign=side===0?sq(u,v):tri(u,v);
    if(sign< -E[i]){missing++;continue;}
    let j=(i+1)%3,l=(i+2)%3;
    if(sign>E[i]&&dst(1-side,j,u,v)<-(E[i]+E[j]+32)&&dst(1-side,l,u,v)<-(E[i]+E[l]+32))forced++;
   }
   if(missing===3)return 4+side;if(forced>=2)return 6+side;
  }
 }
 if(deep>0)for(let side=0;side<2;side++){let g=G.a[side];for(let j=0;j<g.length;j++){let x=g[j][0],y=g[j][1];
  if(blk(side,0,x,y,0,deep,false)&&blk(side,1,x,y,0,deep,false)&&blk(side,2,x,y,0,deep,false))return 8+side;
 }}
 return 0;
}
function contract(a,b){
 for(let it=0;it<4;it++){
  for(let j=0;j<8;j++)if(a[j]>b[j])return false;
  let delta=D-a[0]-a[3],R0=cvCacheGet(b[2])[0],R1=cvCacheGet(a[2])[1],S0=cvCacheGet(b[5])[0],S1=cvCacheGet(a[5])[1];
  let down=a[1]*R0+(D-b[4])*S1,up=(D-b[1])*R1+a[4]*S0;
  if(down>delta*D||up>delta*D||(P+1)*delta<D*D+2*D*(sk(a[1])+sk(a[4])))return false;
  const cap=(i,v)=>{b[i]=min(b[i],Math.ceil(v)+1);},floorcap=(i,v)=>{a[i]=max(a[i],floor(v)-1);};
  let need=max(down,up)/D;
  cap(0,D-a[3]-need);cap(3,D-a[0]-need);
  floorcap(6,a[0]+a[1]*R0/D);cap(6,D-a[3]-(D-b[4])*S1/D);
  cap(0,b[6]-a[1]*R0/D);cap(3,D-a[6]-(D-b[4])*S1/D);
  cap(1,(delta*D-(D-b[4])*S1)/R0);
  cap(4,(delta*D-(D-b[1])*R1)/S0);
  floorcap(1,D-(delta*D-a[4]*S0)/R1);
  floorcap(4,D-(delta*D-a[1]*R0)/S1);
  cap(1,(b[6]-a[0])*D/R0);
  floorcap(4,D-(D-a[3]-a[6])*D/S1);
  for(let i of [0,3]){
   if(a[i]>b[i]||a[i+1]>b[i+1]||a[i+2]>b[i+2])return false;
   let j=(i===0?3:0),v=a[j+1],dX=D-a[i]-a[j],rem=(P+1)*dX/(2*D)-D/2-sk(v);if(rem<0)return false;
   // each depth < 1/6 so sqrt(d(D-d))>=sqrt(5)*d>2.23d
   cap(i+1,rem/2.23);
   let [c,s]=rot(0,-b[i+2]),C=cosAt(30),S=cosAt(60);
   let co=floor((c*C-s*S)/D)-4,si=floor((s*C+c*S)/D)-4;
   if(co>0&&si>0){
    floorcap(i,D-((H+2)*D-(D-b[i+1])*si)/co);
    floorcap(i+1,D-((H+2)*D-(D-b[i])*co)/si);
   }
   // Progressive lower reach to the far vertical edge also bounds the opposite far vertex.
  }
 }
 return a.every((v,i)=>v<=b[i]);
}
function nrun(cfg,depth=33,lim=1e8,offset=0){
 let lo=[0,0,0,0,0,0,0,-5*D/8], hi=[7*D/16,11*D/64,3*D/16,7*D/16,11*D/64,3*D/16,9*D/16,5*D/8],w=[1,1,4,1,1,4,1,4],stats=Array(10).fill(0),open=0,count=0,maxd=0,stack=[[lo,hi,0]],fails=[];
 while(stack.length&&count<lim){let [a,b,k]=stack.pop();count++; if((count%2000000)===0)console.log("checkpoint",cfg,count,maxd,open,stack.length);maxd=max(k,maxd);if(!contract(a,b)){stats[1]++;continue;} let q=ncut(cfg,a,b,k,G0,k>=10?1:0);
 if(!q&&k>=16)q=ncut(cfg,a,b,k,G1,k>=24?2:1);
 if(!q&&k>=31)q=ncut(cfg,a,b,k,G2,2);
 stats[q]++;if(q)continue;
 if(k>=depth){open++;if(fails.length<2)fails.push([a,b]);continue;}
 let ix=0;for(let j=1;j<8;j++)if((b[j]-a[j])*w[j]>(b[ix]-a[ix])*w[ix])ix=j;
 let m=floor((a[ix]+b[ix])/2),al=a.slice(),bh=b.slice();al[ix]=bh[ix]=m;
 stack.push([a,bh,k+1],[al,b,k+1]);}
 return [count,open,maxd,stats,stack.length,fails];
}

function main(){
 let p=process.argv.slice(2);if(p.length>1||(p.length&&p[0]!=='1'&&p[0]!=='-1'))throw Error('optional first sign: 1 or -1');
 let heads=p.length?[Number(p[0])]:sgs;let num=0,bad=0,md=0,total=Array(10).fill(0);
 for(let a of heads)for(let b of sgs)for(let c of sgs){
  const cfg=[a,b,c],out=nrun(cfg,49,18000000);num++;bad+=out[1]+out[4];md=max(md,out[2]);
  for(let i=0;i<10;i++)total[i]+=out[3][i];
  console.log('ROOT',JSON.stringify([cfg,out[0],out[1],out[2],out[3],out[4]]));
 }
 console.log('TOTAL',JSON.stringify({num,total,md,bad}));if(bad)process.exitCode=1;
}
if(require.main===module)main();
