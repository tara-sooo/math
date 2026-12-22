'use strict';
// Rear-corner and opposite-bank contraction in the winning opposite-arrow chart.
// Run all roots or: node check_opposite_tangent_rear_corner.js quarter sign0 sign1 sign2.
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

function tcut(cfg,lo,hi,k,G,deep){
 let c=lo.map((a,i)=>floor((a+hi[i])/2)),r=hi.map((b,i)=>b-c[i]);
 let [e1,dir,quarter,s0,s1,s2]=cfg;const T=[map(0,0,c[0],s0,0),map(1,e1,c[1],s1,dir),[...V[2],c[2],c[3],...rot(90*quarter,c[4]),s2]];
 const E=[64+r[0],64+r[1],64+r[2]+r[3]+4*r[4]];
 const F=[[],[]];
 for(let i=0;i<3;i++){let [vx,vy,bx,by,cc,ss,sg]=T[i],A=cc,B=-sg*ss,C=ss,M=sg*cc;
 F[0].push([A,B,C,M,D*bx-A*vx-B*vy,D*by-C*vx-M*vy]);
 F[1].push([A,C,B,M,D*vx-A*bx-C*by,D*vy-B*bx-M*by]);
 }
 function dst(side,i,x,y){let z=F[side][i],u=floor((z[0]*x+z[1]*y+z[4])/D),v=floor((z[2]*x+z[3]*y+z[5])/D);return side===0?sq(u,v):tri(u,v);}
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



 // The winning (east) vertical side is held exclusively by the first tangent label.
 if(s0===1&&s1===-1){
  const n=[s2*T[2][5],-s2*T[2][4]];if(-n[0]+2*r[4]+4<P/2)return 1;
  const aa=min(lo[3]*(D-lo[3]),hi[3]*(D-hi[3]));
  if((P+1)*(hi[2]*hi[2]-aa)/D<hi[2]*D-4)return 1;
 }
 const aMin=floor(D-(2*(H+1)-D)*D/P)-2,aMax=Math.ceil(D-D*D/(P+1))+2;
 let keys=0;
 const f1=dir?e1:(e1+1)%4,g1=dir?(e1+3)%4:(e1+2)%4;
 const r0can=!(lo[0]>aMax||hi[0]<aMin),r1low=dir?D-hi[1]:lo[1],r1hi=dir?D-lo[1]:hi[1],r1can=!(r1low>aMax||r1hi<aMin);
 keys|=(1<<1)|(1<<f1);if(r0can)keys|=1<<2;if(r1can)keys|=1<<g1;
 // Includes true-corner endpoints: only marks distinct from the own apex are counted.
 const missing=[];for(let k=0;k<4;k++)if((keys&(1<<k))===0)missing.push(k);
 if(missing.length>2||(missing.length===2&&((missing[1]-missing[0])%2===0)))return 1;
 for(let k of missing)if(dst(1,2,K[k][0],K[k][1]) < -E[2])return 1;
 if(missing.length===2){
  let edge=(missing[0]===0&&missing[1]===3)?3:missing[0],n=[[0,-1],[1,0],[0,1],[-1,0]][edge];
  const n2=[s2*T[2][5],-s2*T[2][4]];
  if(n2[0]*n[0]+n2[1]*n[1]+2*r[4]+4<P/2)return 1;
  let dmax=edge===0?hi[3]:edge===1?D-lo[2]:edge===2?D-lo[3]:hi[2];
  let amin=edge%2===0?lo[2]:lo[3],amax=edge%2===0?hi[2]:hi[3];
  let aa=min(amin*(D-amin),amax*(D-amax));
  if((P+1)*(dmax*dmax-aa)/D < dmax*D-4)return 1;
 }
 for(let a of K)if(dst(1,0,a[0],a[1]) < -E[0] && dst(1,1,a[0],a[1]) < -E[1] && dst(1,2,a[0],a[1]) < -E[2])return 1;
 const A=[r[0],r[1],r[2]+r[3]];
 for(let i=0;i<3;i++){
  let j=(i+1)%3,l=(i+2)%3,z=T[i],x=z[2],y=z[3],a=A[i];
  if(dst(1,j,x,y)<-(a+E[j])&&dst(1,l,x,y)<-(a+E[l]))return 2;
 }
 for(let a of G.edges)if(dst(0,a[2],a[0],a[1])<-E[a[2]]&&dst(0,a[3],a[0],a[1])<-E[a[3]])return 3;

 // Exact outward bounds on the true side parameter intervals covered by each endpoint label.
 const anchors=[[lo[0],hi[0],0,0],null,[lo[2],hi[2],lo[3],hi[3]]];
 let A1=rim(e1,lo[1]),B1=rim(e1,hi[1]);anchors[1]=[min(A1[0],B1[0]),max(A1[0],B1[0]),min(A1[1],B1[1]),max(A1[1],B1[1])];
 function reach(i,j){
  let z=T[i],dx=V[j][0]-V[i][0],dy=(V[j][1]-V[i][1])*z[6],xx=(z[4]*dx-z[5]*dy)/D,yy=(z[5]*dx+z[4]*dy)/D,
    ex=16+(i===2?4*r[4]:0),a=anchors[i],b=D;
  if(xx>ex)b=min(b,Math.ceil(D*(D-a[0])/(xx-ex))+2);
  if(xx< -ex)b=min(b,Math.ceil(D*a[1]/(-xx-ex))+2);
  if(yy>ex)b=min(b,Math.ceil(D*(D-a[2])/(yy-ex))+2);
  if(yy< -ex)b=min(b,Math.ceil(D*a[3]/(-yy-ex))+2);
  return b;
 }
 let rr=[[],[],[]];
 for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
  rr[i][j]=reach(i,j);rr[j][i]=reach(j,i);
  if(rr[i][j]+rr[j][i]<D)return 3;
 }
 {let v=F[1][2],ans=false;for(let [x,y] of K){
    let u=floor((v[0]*x+v[1]*y+v[4])/D),w=floor((v[2]*x+v[3]*y+v[5])/D);
    if(min((P*u-D*w)/(2*D),(P*(L-u)-D*w)/(2*D))>=-E[2])ans=true;
  }
  if(!ans)return 1;
 }
 // Compulsory sector from real distance to the other two inverse square masks.
 const RR=[];
 for(let i=0;i<3;i++){
  const j=(i+1)%3,l=(i+2)%3, ax=V[i][0],ay=V[i][1],
   ro=max(L-Math.ceil(1.415*D)-8,min(-dst(0,j,ax,ay)-E[j]-8,-dst(0,l,ax,ay)-E[l]-8));
  RR[i]=ro;
  for(let t of [j,l]){
   let x0=floor(ax+(V[t][0]-ax)*ro/(L+2)),y0=floor(ay+(V[t][1]-ay)*ro/(L+2));
   if(dst(0,i,x0,y0)<-E[i]-12)return 2;
  }
 }

 if(e1===0){
  const d0=s0===1?1:2,d1=s1===(dir?1:-1)?0:2;
  const len=[max(RR[0],floor((D-rr[d0][0])*(L-2)/D)-8),max(RR[1],floor((D-rr[d1][1])*(L-2)/D)-8)];
  for(let i=0;i<2;i++){
   let j=1-i,sgn0=i===0||dir===0?1:-1,sgn1=j===0||dir===0?1:-1;
   let lo0=sgn0===1?hi[i]:hi[i]-len[i],hi0=sgn0===1?lo[i]+len[i]:lo[i];
   let lo1=sgn1===1?hi[j]:hi[j]-RR[j],hi1=sgn1===1?lo[j]+RR[j]:lo[j];
   if(min(hi0,hi1)>max(lo0,lo1)+8)return 2;
  }
 }
 if(k>=5){
  for(let i=0;i<3;i++){
   let j=(i+1)%3,l=(i+2)%3;
   const fx=F[0][i];
   for(let frac of [0,2,4])for(let w of (frac===0?[2]:[0,1,2,3,4])){
    let mult=frac*(RR[i]-16)/(4*(L+2)),dx=floor(mult*((4-w)*(V[j][0]-V[i][0])+w*(V[l][0]-V[i][0]))/4),
    dy=floor(mult*((4-w)*(V[j][1]-V[i][1])+w*(V[l][1]-V[i][1]))/4),
    x=V[i][0]+dx,y=V[i][1]+dy,u=floor((fx[0]*x+fx[1]*y+fx[4])/D),v=floor((fx[2]*x+fx[3]*y+fx[5])/D),
    ei=A[i]+32+(i===2?Math.ceil(2*r[4]*(abs(dx)+abs(dy)+6)/D):0);
    for(let m of [j,l]){
     let iz=F[1][m],xx=floor((iz[0]*u+iz[1]*v+iz[4])/D),yy=floor((iz[2]*u+iz[3]*v+iz[5])/D),
     dist=min(1.415*D,abs(u-T[m][2])+abs(v-T[m][3])+2*(ei+A[m])+8),
     err=ei+A[m]+40+(m===2?Math.ceil(2*r[4]*dist/D):0),rr0=RR[m]-err-12;
     if(rr0>0&&tri(xx,yy)>err+12&&(xx-V[m][0])**2+(yy-V[m][1])**2<rr0*rr0)return 2;
    }
   }
  }
 }
 if(k>=5){
  const nd=k<12?2:k<19?4:6,nn=k<13?4:8;
  for(let i=0;i<3;i++)if(blk(0,i,V[i][0],V[i][1],3,nd,true))return 3;
  for(let a of G0.edges)if(blk(0,a[2],a[0],a[1],4,nd,true)&&blk(0,a[3],a[0],a[1],4,nd,true))return 3;

 
  // Physical ownership of the winning rim elbow and its uniquely located source switch.
  for(let z=0;z<=nn;z++){
   if(blk(1,0,D,z*D/nn,0,nd,true))return 3;
   const ax=floor((1-z/nn)*c[0]+z/nn*D),err=Math.ceil((1-z/nn)*r[0])+4;
   if(blk(1,0,ax,0,err,nd,true))return 3;
  }
  const j=s0===1?1:2, vv=F[1][0],zxx=floor((vv[0]*D+vv[4])/D),zyy=floor((vv[2]*D+vv[5])/D);
  if(blk(0,j,zxx,zyy,r[0]+16,nd,true))return 3;
  if(s0===1&&s1===-1){
   const xs=2*D-L-c[0]-c[1];for(let z=0;z<=nn;z++){
    if(blk(1,2,0,z*D/nn,0,nd,true))return 3;
    if(blk(1,2,floor((z/nn)*xs),D,Math.ceil((z/nn)*(r[0]+r[1]+2))+4,nd,true))return 3;
    if(blk(1,2,floor((z/nn)*c[0]),0,Math.ceil((z/nn)*r[0])+4,nd,true))return 3;
   }
  }
  // Mandatory actual closed subarms; equality at the inferred endpoint follows by closure.
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j){
    let n=D-rr[j][i];if(n<D/32)continue;
    for(let den of [1,2]){let t=floor(n/den),x=floor(V[i][0]+t*(V[j][0]-V[i][0])/D),y=floor(V[i][1]+t*(V[j][1]-V[i][1])/D);
     if(blk(0,i,x,y,4,nd,true))return 3;
    }
  }
  // At least one whole true square side must belong to one closed target material.
  let possible=false;
  for(let e=0;e<4&&!possible;e++)for(let i=0;i<3&&!possible;i++){
   let ok=true;
   for(let j=0;j<=nn&&ok;j++){const q=rim(e,j*D/nn);if(blk(1,i,q[0],q[1],0,nd,true))ok=false;}
   if(ok)possible=true;
  }
  if(!possible)return 1;
 }
 if(deep>0){
  for(let a of G0.edges)if(blk(0,a[2],a[0],a[1],4,deep,false)&&blk(0,a[3],a[0],a[1],4,deep,false))return 3;
  for(let a of K)if(blk(1,0,a[0],a[1],0,deep,false)&&blk(1,1,a[0],a[1],0,deep,false)&&blk(1,2,a[0],a[1],0,deep,false))return 2;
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


function winnerContract(cfg,lo,hi){
 const [ed,dr,q,s0,s1,s2]=cfg,am=floor((lo[0]+hi[0])/2),ra=hi[0]-am,
  mi=floor((lo[4]+hi[4])/2),du=hi[4]-mi;
 const [A,SN]=rot(90*q,mi);
 // Integer approximate target normals of the three halfplanes of f_2(S).
 const dl=[floor((A*P/D+s2*SN)/2),floor((SN*P/D-s2*A)/2)],
       drt=[floor((-A*P/D+s2*SN)/2),floor((-SN*P/D-s2*A)/2)],
       ax=[s2*SN,-s2*A];
 const hs=[];
 function target(x,y,err){
   const e=3*du+err+64;
   // n.(q-y2)>=0 for the two wing normals; ax.(q-y2)<=H.
   for(let n of [dl,drt])hs.push([-n[0],-n[1],-n[0]*x-n[1]*y-D*e]);
   hs.push([ax[0],ax[1],ax[0]*x+ax[1]*y-D*(H+1+e)]);
 }
 function source(x,y,err){
  const dx=x-V[2][0],dy=s2*(y-V[2][1]),u=floor((A*dx-SN*dy)/D),v=floor((SN*dx+A*dy)/D),e=4*du+err+64;
  lo[2]=max(lo[2],-u-e);hi[2]=min(hi[2],D-u+e);
  lo[3]=max(lo[3],-v-e);hi[3]=min(hi[3],D-v+e);
 }
 let leap=D;
 if(s0===1&&s1===1)leap=Math.ceil((2*(L+1)-3*D+2*hi[0]+hi[1])*D/P)+8;
 else if(s0===-1&&s1===-1){let h=floor((2*L-3*D+lo[0]+2*lo[1])*D/(P+1))-8;
  leap=Math.ceil(((P+1)*(D-lo[0])/D-h)/2)+8;}
 else if(s0===-1&&s1===1)leap=Math.ceil((L+1-D+2*hi[0]-lo[1])*D/P)+8;
 else leap=0;
 const wx=max(floor(D/10),D-leap);target(0,0,0);target(lo[0],0,0);target(0,wx,0);
 if(s0===1&&s1===-1){
  let tx=2*D-(L+1)-hi[0]-hi[1];if(tx>0)target(tx,D,0);
  // The full open source cap y>1 (and its closure) misses both fixed inverse masks.
  source(floor(D*D/(P+1)),D,8);source(L-floor(D*D/(P+1)),D,8);
 }else{
  function wall(t){if(s0===1)source(D-am,t,ra+8);
   else source(floor((D-am+P*t/D)/2),floor((P*(D-am)/D-t)/2),ra+16);}
  if(s0===1){wall(D);let t=Math.ceil((3*D-L-lo[0]-2*lo[1])*D/P)+16;if(t<D)wall(max(t,0));}
  else {wall(0);let t=s1===1?floor((L-D-hi[0]+2*lo[1])*D/(P+1))-16:floor((2*L-3*D+lo[0]+2*lo[1])*D/(P+1))-16;if(t>0)wall(min(D,t));}
 }
 for(let w=0;w<3;w++){
  if(lo[2]>hi[2]||lo[3]>hi[3])return false;
  for(let [a,b,c] of hs){const xx=a>0?hi[2]:lo[2],yy=b>0?hi[3]:lo[3],v=a*xx+b*yy-c+16;
   if(v<0)return false;
   if(a>0)lo[2]=max(lo[2],floor(xx-v/a)-2);if(a<0)hi[2]=min(hi[2],Math.ceil(xx+v/(-a))+2);
   if(b>0)lo[3]=max(lo[3],floor(yy-v/b)-2);if(b<0)hi[3]=min(hi[3],Math.ceil(yy+v/(-b))+2);
  }
 }
 return lo[2]<=hi[2]&&lo[3]<=hi[3];
}

function trun(cfg,md=43,lim=3e6){if(cfg[0]!==2||cfg[1]!==0)throw Error('this checker is only for opposite arrows and the winner choice');
 let lo=[0,0,0,0,-D/2],hi=[D,D,D,D,D/2],stack=[[lo,hi,0]],n=0,o=0,m=0,st=Array(10).fill(0),bad=[];
 while(stack.length&&n<lim){let [a,b,k]=stack.pop();n++;m=max(m,k);
  const amin=floor(D-(2*(H+1)-D)*D/P)-2, summax=Math.ceil(D-D*D/(P+1))+2;
  a[0]=max(a[0],amin);b[0]=min(b[0],summax-a[1]+1);b[1]=min(b[1],summax-a[0]+1);
  if(a[0]>b[0]||a[1]>b[1]||!winnerContract(cfg,a,b)){st[1]++;continue;}
  let j=tcut(cfg,a,b,k,G0,k>=13?1:0);
  if(!j&&k>=19)j=tcut(cfg,a,b,k,G1,k>=26?2:1);
  if(!j&&k>=34)j=tcut(cfg,a,b,k,G2,2);
  if(!j&&k>=41)j=tcut(cfg,a,b,k,G3,3);
  st[j]++;if(j)continue;if(k>=md){o++;if(bad.length<2)bad.push([a,b]);continue;}
  let ix=0;for(let l=1;l<5;l++)if((l===4?4:1)*(b[l]-a[l])>(ix===4?4:1)*(b[ix]-a[ix]))ix=l;
  let h=floor((a[ix]+b[ix])/2),al=a.slice(),bh=b.slice();al[ix]=bh[ix]=h;stack.push([a,bh,k+1],[al,b,k+1]);
 }
 return [n,o,m,st,stack.length,bad];
}

function main(args=process.argv.slice(2)){
 const cfgs=[];
 if(args.length===4){const [q,a,b,c]=args.map(Number);if(!Number.isInteger(q)||q<0||q>3||![a,b,c].every(x=>x===1||x===-1))throw Error('quarter=0..3 signs=+-1');cfgs.push([2,0,q,a,b,c]);}
 else if(args.length===0)for(let q=0;q<4;q++)for(let a of sgs)for(let b of sgs)for(let c of sgs)cfgs.push([2,0,q,a,b,c]);
 else throw Error('usage: node check_opposite_tangent_rear_corner.js [quarter sign0 sign1 sign2]');
 let sum=0,depth=0,bad=0,vec=Array(10).fill(0);
 for(let cfg of cfgs){const v=trun(cfg,53,3000000);sum+=v[0];depth=max(depth,v[2]);bad+=v[1]+v[4];for(let i=0;i<10;i++)vec[i]+=v[3][i];console.log('root',JSON.stringify([cfg,...v.slice(0,5)]));if(v[1]||v[4])console.log('OPEN',JSON.stringify(v[5]));}
 console.log('TOTAL',JSON.stringify([cfgs.length,sum,depth,bad,vec]));if(bad)process.exitCode=1;
}
if(require.main===module)main();
