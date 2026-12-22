'use strict';
// Exact fixed-point certificates for all three triangle tips on square rim.
// To run: node check_triangle_square_rim.js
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
function cut(cfg,lo,hi,k,G,deep){
 let [e1,h1,e2,h2,s0,s1,s2]=cfg,N=h2===2?4:3,c=[],r=[];
 for(let n=0;n<N;n++){c[n]=floor((lo[n]+hi[n])/2);r[n]=hi[n]-c[n];}
 const T=[map(0,0,c[0],s0,0),map(1,e1,c[1],s1,h1),map(2,e2,c[2],s2,h2,N===4?c[3]:undefined)];
 const E=[64+r[0],64+r[1],64+r[2]+(N===4?4*r[3]:0)], failTI=(i,x,y,t=0)=>tri(...iv(T[i],x,y)) < -E[i]-t, insQ=(i,x,y)=>sq(...fw(T[i],x,y));
 for(let [x,y] of K)if(failTI(0,x,y)&&failTI(1,x,y)&&(N===4||failTI(2,x,y)))return 1;
 // At all rim tips at least one foreign mask must contain the apex; at a nontangent tip both are necessary in the actual model.
 for(let i=0;i<3;i++){let j=(i+1)%3,l=(i+2)%3,x=T[i][2],y=T[i][3],t=r[i]+8;
  let a=failTI(j,x,y,t),b=failTI(l,x,y,t);if(i===2&&N===4?(a||b):(a&&b))return 2;}
 for(let [x,y,i,j] of G.edges)if(insQ(i,x,y)<-E[i]&&insQ(j,x,y)<-E[j])return 3;
 const fns=[fw,iv],tests=[tri,sq];
 function bad(side,x,y,err,i,n){
  const opp=1-side, a=fns[side](T[i],x,y), e=err+96+E[i];
  if(tests[opp](...a)<-e)return true;
  if(n<=0)return false;
  for(let j=0;j<3;j++)if(j!==i){
   let b=fns[opp](T[j],...a),eb=e+96+E[j];if(tests[side](...b)<=eb)continue;
   if(bad(side,...b,eb,(j+1)%3,n-1)&&bad(side,...b,eb,(j+2)%3,n-1))return true;
  }
  return false;
 }
 for(let side=0;side<2;side++){const opp=1-side,fn=fns[side],rev=fns[opp],od=tests[opp],sd=tests[side];
  for(let [x,y] of G.a[side]){
   let misses=0,forced=0;
   for(let i=0;i<3;i++){let v=fn(T[i],x,y),z=od(...v);
    if(z<-E[i])misses++;
    else if(z>E[i]){let j=(i+1)%3,l=(i+2)%3;
     if(sd(...rev(T[j],...v))<-(E[i]+E[j]+32)&&sd(...rev(T[l],...v))<-(E[i]+E[l]+32))forced++;}
   }
   if(misses===3)return 4+side;if(forced>=2)return 6+side;
  }
 }
 if(deep>0)for(let side=0;side<2;side++)for(let [x,y] of G.a[side])if(bad(side,x,y,0,0,deep)&&bad(side,x,y,0,1,deep)&&bad(side,x,y,0,2,deep))return 8+side;
 return 0;
}
function run(cfg,md=43,limit=1e8){
 let free=cfg[3]===2,lo=free?[0,0,0,-5*D/8]:[0,0,0],hi=free?[D,D,D,5*D/8]:[D,D,D],N=lo.length,stats=Array(10).fill(0),open=0,maxd=0,count=0,stack=[[lo,hi,0]],fails=[];
 while(stack.length&&count<limit){
  let [a,b,d]=stack.pop();maxd=max(maxd,d);count++;
  let c=cut(cfg,a,b,d,G0,0);
  if(!c&&d>=8)c=cut(cfg,a,b,d,G1,d>=13?1:0);
  if(!c&&d>=23)c=cut(cfg,a,b,d,G2,2);
  if(!c&&d>=33)c=cut(cfg,a,b,d,G3,3);
  stats[c]++;if(c)continue;
  if(d>=md){open++;if(fails.length<2)fails.push([a,b]);continue;}
  let ix=0;for(let i=1;i<N;i++)if((i===3?4:1)*(b[i]-a[i])>(ix===3?4:1)*(b[ix]-a[ix]))ix=i;
  let m=floor((a[ix]+b[ix])/2),p=a.slice(),q=b.slice();p[ix]=q[ix]=m;
  stack.push([a,q,d+1],[p,b,d+1]);
 }
 return [count,open,maxd,stats,stack.length,fails];
}
let total=Array(10).fill(0),roots=0,bad=0,md=0,arr=[];
for(let e1=0;e1<4;e1++)for(let h1=0;h1<2;h1++)for(let e2=0;e2<4;e2++){
 for(let h2=0;h2<3;h2++)for(let s0 of sgs)for(let s1 of sgs)for(let s2 of sgs){
 let cfg=[e1,h1,e2,h2,s0,s1,s2],out=run(cfg,43,10000000);
 roots++;md=max(md,out[2]);bad+=out[1]+out[4];if(out[1]||out[4]){console.log('SURV',JSON.stringify([cfg,out]));arr.push([cfg,out[1],out[4]]);}
 for(let t=0;t<10;t++)total[t]+=out[3][t];
 }
 console.log('row',e1,h1,e2,roots,total.reduce((a,b)=>a+b,0),bad,md);
}
console.log('ALL',JSON.stringify({roots,total,bad,md,arr}));if(bad)process.exitCode=1;
