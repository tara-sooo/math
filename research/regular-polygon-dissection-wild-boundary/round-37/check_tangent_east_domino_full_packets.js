// R37 full target-split certificate, (2,1,1) at the ordinary switch; the three-core assumptions are essential.
'use strict';
// One actual forward corner, and a separate top or west unit-bar double.
// The bottom rim and one true source-side switch are fixed simultaneously. Outputs incomplete on a nonempty DFS stack.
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
 let den=R*Z-DD*B; let val=[u?Number(DD*Z/B):1e12,den>0n?Number(DD*(DD*Z+R*B)/den):D/2];cvcache.set(u,val);return val;}
function sk(x){let p=skcache.get(x);if(p===undefined){p=Number(isqrt(BI(x)*(DD-BI(x))));skcache.set(x,p);}return p;}
const base=Array.from({length:3},()=>new Map);
function ch3(i,u,sign){
 let key=u*2+(sign===1?0:1),data=base[i].get(key);if(data)return data;
 let angle=(i===0?30:(i===1?210:90))-sign*angV[i];
 if(i===2)data=[cosAt(30-sign*angV[2]),cosAt(90-30+sign*angV[2])];
 else{
 let [co,si]=rot(0,-u),ca=cosAt(angle),sa=cosAt(90-angle);
 data=[floor((ca*co-sa*si)/D),floor((sa*co+ca*si)/D)];
 }
 base[i].set(key,data);return data;
}
function leftCone(sg,u){const t=180-sg*30,[a,b]=rot(0,u),c=cosAt(t),s=cosAt(90-t);return [floor((c*a-s*b)/D),floor((s*a+c*b)/D)];}
function ncut(cfg,lo,hi,k,G,deep,last=false){
 const r=lo.map((a,i)=>hi[i]-floor((a+hi[i])/2)),c=lo.map((a,i)=>hi[i]-r[i]);
 const mode=cfg[3],quarter=cfg[4],pre=(mode===0?1:0), jArrow=cfg[2]===1?0:1;
 const T=[[...V[0],c[0],c[1],...leftCone(cfg[0],c[2]),cfg[0]],[...V[1],D-c[3],D-c[4],...rot(90*quarter,c[5]),cfg[1]],[...V[2],c[6],0,...ch3(2,0,cfg[2]),cfg[2]]];
 const E=[80+r[0]+r[1]+4*r[2],80+r[3]+r[4]+4*r[5],80+r[6]];
 const F=[[],[]];
 for(let i=0;i<3;i++){let [vx,vy,bx,by,cc,ss,sg]=T[i],A=cc,B=-sg*ss,C=ss,M=sg*cc;
 F[0].push([A,B,C,M,D*bx-A*vx-B*vy,D*by-C*vx-M*vy]);
 F[1].push([A,C,B,M,D*vx-A*bx-C*by,D*vy-B*bx-M*by]);
 }
 function dst(side,i,x,y){let z=F[side][i],u=floor((z[0]*x+z[1]*y+z[4])/D),v=floor((z[2]*x+z[3]*y+z[5])/D);return side===0?sq(u,v):tri(u,v);}
 const cornerList=[[2,1],[2,2],[0,3],[1,0]];
 for(let [l,kk] of cornerList)if(dst(1,l,...K[kk])< -E[l])return 2;
 const h=c[6];if(dst(1,0,h,0)<-E[0]-r[6]-8)return 2; if(dst(1,pre,h,0)<-E[pre]-r[6])return 2;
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
 const A=[r[0]+r[1],r[3]+r[4],r[6]];
 for(let i=0;i<3;i++){const j=(i+1)%3,l=(i+2)%3,z=T[i],a=A[i];if(dst(1,j,z[2],z[3]) < -a-E[j] && dst(1,l,z[2],z[3])< -a-E[l])return 2;}
 const anchors=[[lo[0],hi[0],lo[1],hi[1]],(mode===0?[D-hi[3],D-lo[3],D-hi[4],D-lo[4]]:[D-hi[4],D-lo[4],lo[3],hi[3]]),[lo[6],hi[6],0,0]];
 function reach(i,j){
  let z=T[i],dx=V[j][0]-V[i][0],dy=(V[j][1]-V[i][1])*z[6],xx=(z[4]*dx-z[5]*dy)/D,yy=(z[5]*dx+z[4]*dy)/D,
    ex=20+(i===2?0:4*r[i===0?2:5]),a=anchors[i],b=D;
  if(xx>ex)b=min(b,Math.ceil(D*(D-a[0])/(xx-ex))+2);
  if(xx< -ex)b=min(b,Math.ceil(D*a[1]/(-xx-ex))+2);
  if(yy>ex)b=min(b,Math.ceil(D*(D-a[2])/(yy-ex))+2);
  if(yy< -ex)b=min(b,Math.ceil(D*a[3]/(-yy-ex))+2);
  return b;
 }

 function splitBound(i,j){
  const k0=1-pre;if(i===k0||(i===2&&j===jArrow))return D;
  const a=iv(T[k0],...fw(T[i],...V[i])),b=iv(T[k0],...fw(T[i],...V[j]));
  // Endpoint f_i(v_j) may leave Q. The first map is controlled on all source hosts,
  // the second rotation's error grows with distance from its target anchor.
  // |f_i(v_j)-y_k| <= L+sqrt(2)<3, so use 8*angular radius, not the one-host bound.
  const ex=E[i]+E[k0]+(k0===0?8*r[2]:8*r[5])+220;
  const hh=p=>[p[1],(P*p[0]/D-p[1])/2,(P*(L-p[0])/D-p[1])/2];
  const aa=hh(a),bb=hh(b);let up=D;
  for(let m=0;m<3;m++){const p=aa[m]+ex,q=bb[m]+ex;if(p<0)return -D;if(q<0)up=min(up,Math.ceil(D*p/(p-q))+8);}
  return up;
 }

 let rr=[[],[],[]];
 for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
  rr[i][j]=min(reach(i,j),splitBound(i,j));rr[j][i]=min(reach(j,i),splitBound(j,i));if(min(rr[i][j],rr[j][i])<0)return 3;
  if(rr[i][j]+rr[j][i]<D)return 3;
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

 if(k>=5){
  for(let i=0;i<3;i++){
   let j=(i+1)%3,l=(i+2)%3;
   const fx=F[0][i];
   for(let frac of [0,2,4])for(let w of (frac===0?[2]:[0,1,2,3,4])){
    let mult=frac*(RR[i]-16)/(4*(L+2)),dx=floor(mult*((4-w)*(V[j][0]-V[i][0])+w*(V[l][0]-V[i][0]))/4),
    dy=floor(mult*((4-w)*(V[j][1]-V[i][1])+w*(V[l][1]-V[i][1]))/4),
    x=V[i][0]+dx,y=V[i][1]+dy,u=floor((fx[0]*x+fx[1]*y+fx[4])/D),v=floor((fx[2]*x+fx[3]*y+fx[5])/D),
    ei=A[i]+32+(i===2?0:Math.ceil(2*r[i===0?2:5]*(abs(dx)+abs(dy)+6)/D));
    for(let m of [j,l]){
     let iz=F[1][m],xx=floor((iz[0]*u+iz[1]*v+iz[4])/D),yy=floor((iz[2]*u+iz[3]*v+iz[5])/D),
     dist=min(1.415*D,abs(u-T[m][2])+abs(v-T[m][3])+2*(ei+A[m])+8),
     err=ei+A[m]+40+(m===2?0:Math.ceil(2*r[m===0?2:5]*dist/D)),rr0=RR[m]-err-12;
     if(rr0>0&&tri(xx,yy)>err+12&&(xx-V[m][0])**2+(yy-V[m][1])**2<rr0*rr0)return 2;
    }
   }
  }
 }

 function cp(side,i,x,y){
  const z=F[side][i];return [floor((z[0]*x+z[1]*y+z[4])/D),floor((z[2]*x+z[3]*y+z[5])/D)];
 }
 
 // In either tag the complete named first-imaged rim paths form a planar forest.
 // Test only actual compulsory closed subsegments. All crossing tests are strict.
 function packetCut(kind){
  if(k<4)return false;
  const eTag=kind===0?(mode===0?[[2],[2,0,1],[1]]:[[2],[2,1],[1]]):
       kind===1?(mode===0?[[2,0],[0,1],[1]]:[[2,1],[1],[1,0]]):[[2],[2,0],[0,1]];
  const edgeID=(i,j)=>i+j===1?0:(i+j===2?1:2);
  function sideVal(tag,side,p){
   if(tag===1)return [p[1],D-p[0],D-p[1],p[0]][side];
   return side===0?p[1]:(side===1?P*p[0]/D-p[1]:P*(L-p[0])/D-p[1])/2;
  }
  const all=[[],[]];
  function seg(tag,l,e,a,b,ea=0,eb=0,tipStart=false){
   if(a[0]===b[0]&&a[1]===b[1])return;
   all[tag].push({l,e,a,b,ea,eb,t:tipStart,A:cp(tag,l,...a),B:cp(tag,l,...b)});
  }
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j){
   let t=max(0,D-rr[j][i]-8,floor((RR[i]-24)*D/(L+2)));
   if(i===2&&j===jArrow)t=max(t,floor((D-hi[6]-16)*D/(L+2)));
   if(i===jArrow&&j===2)t=max(t,floor((L-D+lo[6]-20)*D/(L+2)));
   if(t<=5)continue;
   const w=V[i],z=V[j],b=[floor(w[0]+(z[0]-w[0])*t/D),floor(w[1]+(z[1]-w[1])*t/D)];
   seg(0,i,edgeID(i,j),w,b,6,10,true);
  }
  // First and last known legs on the tangent facet, with exact movable switch.
  if(kind!==0||mode===0)seg(1,pre,0,K[0],[h,0],0,r[6]+2);seg(1,2,0,[h,0],K[1],r[6]+2,0,true);
  function range(l,e){
   const w=cp(1,l,...K[e]),z=cp(1,l,...K[(e+1)%4]);let a=0,b=D;
   for(let f=0;f<3;f++){
    const tol=E[l]+150,A=sideVal(0,f,w)+tol,B=sideVal(0,f,z)+tol;
    if(A<0&&B<0)return [D,0];
    if(A<0)a=max(a,floor(-D*A/(B-A))-4);
    if(B<0)b=min(b,Math.ceil(D*A/(A-B))+4);
   } return [max(0,a),min(D,b)];
  }
  for(let e=1;e<4;e++){
   let lbl=eTag[e-1],sp=lbl.map(l=>range(l,e));
   for(let j=0;j<lbl.length;j++){
    let a=0,b=D;
    for(let u=0;u<j;u++)a=max(a,sp[u][1]+6);
    for(let u=j+1;u<lbl.length;u++)b=min(b,sp[u][0]-6);
    if(b<=a+2)continue;seg(1,lbl[j],e,rim(e,a),rim(e,b));
   }
  }

  // Under its named motion any compulsory rim segment maps to the physical seam.
  // A point mapped strictly into a unique other open material is impossible.
  function lost(tag,F){
   const tar=1-tag,eps=E[F.l]+max(F.ea,F.eb)+180;
   function vs(s,p){return s===1?[p[0],D-p[0],p[1],D-p[1]]:[p[1],(P*p[0]/D-p[1])/2,(P*(L-p[0])/D-p[1])/2];}
   function span(a,b,shift){
    let u=0,v=1;for(let e=0;e<a.length;e++){let l=a[e]+shift,h=b[e]+shift;if(l<0&&h<0)return null;
     if(l<0)u=max(u,-l/(h-l));if(h<0)v=min(v,l/(l-h));}return u<=v?[u,v]:null;
   }
   for(let i=0;i<3;i++)if(i!==F.l){ // own reverse lies on original host rim and cannot force open
    const p=cp(tar,i,...F.A),q=cp(tar,i,...F.B),e=eps+E[i]+100;
    let s=span(vs(tag,p),vs(tag,q),-e-80);if(!s)continue;
    let possible=[];for(let j=0;j<3;j++)if(j!==i){
     let v=span(vs(tar,cp(tag,j,...p)),vs(tar,cp(tag,j,...q)),e+E[j]+140);if(v)possible.push(v);}
    possible.sort((a,b)=>a[0]-b[0]);let u=s[0];possible.push([s[1],s[1]]);
    for(let [lo,hi] of possible){
     if(lo>u+1e-9){const t=(u+min(lo,s[1]))/2;
      if(t>=s[0]&&t<s[1]){
       const x=[floor(F.A[0]+t*(F.B[0]-F.A[0])),floor(F.A[1]+t*(F.B[1]-F.A[1]))],y=cp(tar,i,...x);
       if(dst(tar,i,...x)>e+40&&[(i+1)%3,(i+2)%3].every(j=>dst(tag,j,...y)<-e-E[j]-64))return true;
      }
     }u=max(u,hi);if(u>=s[1])break;
    }
   }return false;
  }
  if(k>=9)for(let tag=0;tag<2;tag++)for(const F of all[tag])if(lost(tag,F))return true;

  for(let tag=0;tag<2;tag++){
   const q=all[tag],edges=new Map,hitSides=[new Set,new Set,new Set];
   for(let u=0;u<q.length;u++)for(let v=u+1;v<q.length;v++){
    const A=q[u],B=q[v];if(A.l===B.l)continue;
    const base=E[A.l]+E[B.l]+200;
    const ap=sideVal(tag,B.e,cp(1-tag,B.l,...A.A)),az=sideVal(tag,B.e,cp(1-tag,B.l,...A.B)),
          bp=sideVal(tag,A.e,cp(1-tag,A.l,...B.A)),bz=sideVal(tag,A.e,cp(1-tag,A.l,...B.B));
    const as=ap>base+A.ea?1:ap< -base-A.ea?-1:0,ae=az>base+A.eb?1:az< -base-A.eb?-1:0,
          bs=bp>base+B.ea?1:bp< -base-B.ea?-1:0,be=bz>base+B.eb?1:bz< -base-B.eb?-1:0;
    if(as*ae!==-1||bs*be!==-1)continue;
    if((A.t&&as>0)||(B.t&&bs>0))return true;
    const key=3*min(A.l,B.l)+max(A.l,B.l);if(edges.has(key))return true;
    edges.set(key,1);hitSides[A.l].add(A.e);hitSides[B.l].add(B.e);
    for(let [F,J,sgn] of [[A,B,as],[B,A,bs]]){
     const x=sgn>0?F.A:F.B,p=sgn>0?F.a:F.b,pe=sgn>0?F.ea:F.eb;
     if(dst(1-tag,J.l,...x)< -base-pe)return true; // inward tail fits other entire host
     // F-bad at its own carried point p back home. At Y the I core is good.
     let also=false;
     for(let m=0;m<3;m++)if(m!==F.l){
      if(tag===1&&F.e===0&&m===2&&F.l===pre&&sgn<0)continue;
      if(dst(tag,m,...p)>=-pe-E[m]-100){also=true;break;}
     }
     if(!also)return true;
    }
   }
   if(edges.size===3&&(tag===0||hitSides.some(ss=>ss.size>1)))return true;
  }
  return false;
 }
 
 function areaSuggestion(tag,level){
  // Every rejecting witness is rechecked at an integer point. The clipper only nominates a point.
  const shape=tag===0?V:K,s2=1-tag;
  const g=shape.map(x=>x.slice());
  function vals(e,pt){return e===1?[pt[0],D-pt[0],pt[1],D-pt[1]]:[pt[1],(P*pt[0]/D-pt[1])/2,(P*(L-pt[0])/D-pt[1])/2];}
  function plane(w,margin=0){const z=w([0,0]),x=w([D,0]),y=w([0,D]);return z.map((q,i)=>[(x[i]-q)/D,(y[i]-q)/D,q-margin]);}
  function cut(g,a,sgn=1){
   if(!g.length)return g;
   let out=[],p=g[g.length-1],u=sgn*(a[0]*p[0]+a[1]*p[1]+a[2]);
   for(let q of g){let v=sgn*(a[0]*q[0]+a[1]*q[1]+a[2]);if((u>=0)!==(v>=0)){const r=u/(u-v);out.push([p[0]+r*(q[0]-p[0]),p[1]+r*(q[1]-p[1])]);}if(v>=0)out.push(q);p=q;u=v;}return out;}
  function center(g){let x=0,y=0;for(let q of g){x+=q[0];y+=q[1];}return [floor(x/g.length),floor(y/g.length)];}
  const zz=[0,1,2].map(i=>plane(p=>vals(s2,cp(tag,i,...p))));
  function reg(g,ms,n,wit){
   if(!g.length)return false;
   if(n===ms.length){let p=center(g);return (tag===0?tri:sq)(...p)>8&&wit(p);}
   for(let a of ms[n]){const v=cut(g,a,-1);if(v.length&&reg(v,ms,n+1,wit))return true;}return false;
  }
  const clear=(a,err)=>a.map(v=>[v[0],v[1],v[2]+err+128]);
  const cutin=(g,a,e)=>{for(const [x,y,z] of a){g=cut(g,[x,y,z-e-128]);if(!g.length)break;}return g;};
  if(reg(g,zz.map((a,i)=>clear(a,E[i])),0,p=>[0,1,2].every(i=>dst(tag,i,...p)<-E[i]-40)))return 4+tag;
  if(level<2)return 0;
  const seq=[0,1,2].map(i=>[0,1,2].map(j=>j===i?[]:plane(p=>vals(tag,cp(s2,j,...cp(tag,i,...p))))));
  function force(i,p){
   if(dst(tag,i,...p)<=E[i]+40)return false;
   const y=cp(tag,i,...p);
   for(const m of [(i+1)%3,(i+2)%3])if(dst(s2,m,...y)>=-E[i]-E[m]-96)return false;
   return true;
  }
  for(let i=0;i<3;i++)for(let l=i+1;l<3;l++){let G=cutin(cutin(g,zz[i],E[i]),zz[l],E[l]);if(!G.length)continue;
   let ms=[];for(const m of [i,l])for(const j of [(m+1)%3,(m+2)%3])ms.push(clear(seq[m][j],E[m]+E[j]+40));
   if(reg(G,ms,0,p=>force(i,p)&&force(l,p)))return 6+tag;
  }
  return 0;
 }

 if(packetCut(2))return 2;

 // In the triple-Y stratum the square-side core k0 separates the other two
 // open materials off k0.  With its motion stationary, every open convex cap
 // and every one of its common re-entries has one shared next label.
 function tripleCap(kind){
  const k0=1-pre;if(dst(1,k0,h,0)<-E[k0]-r[6]-16)return true;
  if(k<5)return false;
  const colors=kind===0?[[1,0],[2,1],[2,2],[1,3]]:kind===1?(mode===0?[[1,0],[2,1],[0,2],[1,3]]:[[0,0],[2,1],[1,2],[1,3]]):[[1,0],[2,1],[2,2],[0,3]];
  const tagged=[];for(let [l,e] of colors)if(l!==k0)tagged.push([K[e],l]);
  const n=k<12?4:k<20?6:8;
  for(let t=0;t<=n;t++){let p=floor(D*t/n);if(p<lo[6])tagged.push([[p,0],pre]);if(p>hi[6])tagged.push([[p,0],2]);}
  let bases=[];
  for(let i=0;i<=n;i++)for(let j=0;j<=n;j++)if(i*j===0||i===n||j===n||(i+j)%2===0)bases.push([floor(D*i/n),floor(D*j/n)]);
  function d(e,p){const [x,y]=p;return e===0?y:e===1?(P*x/D-y)/2:(P*(L-x)/D-y)/2;}
  function accept(l,Pts,n){
   const nxt=[];for(const [p,err] of Pts){
    const ee=err+E[l]+78,z=cp(1,l,...p);if(tri(...z)<-ee-20)return false;
    if(n>1){
     const uu=ee+E[k0]+78,y=cp(0,k0,...z);
     if(sq(...y)>uu+20)nxt.push([y,uu]);}
   }
   if(n<=1||!nxt.length)return true;
   return accept(pre,nxt,n-1)||accept(2,nxt,n-1);
  }
  const ro=k<10?1:k<15?2:k<23?3:k<31?4:5;
  for(let e=0;e<3;e++){
   const mv=q=>d(e,cp(1,k0,...q)),tol=E[k0]+120;
   let pts=bases.filter(q=>mv(q)<-tol).map(q=>[q,0]);
   // Add inner points near the cut endpoints; all nominations rechecked.
   for(let j=0;j<4;j++){let a=K[j],b=K[(j+1)%4],s=mv(a)+tol+200,t=mv(b)+tol+200;
    if(s*t>=0)continue;let ta=s/(s-t),ra=[floor(a[0]+ta*(b[0]-a[0])),floor(a[1]+ta*(b[1]-a[1]))];
    if(sq(...ra)>=0&&mv(ra)<-tol)pts.push([ra,0]);
   }
   let fixed=-1;for(let [q,l] of tagged)if(mv(q)<-tol){if(fixed>=0&&fixed!==l)return true;fixed=l;pts.push([q,0]);}
   if(pts.length&&(fixed>=0?!accept(fixed,pts,ro):!accept(pre,pts,ro)&&!accept(2,pts,ro)))return true;
  }return false;
 }

 if(tripleCap(2))return 2;
 function rollout(side,i,ax,ay,bx,by,steps,noFirstEnd,initialErr=0,getSet=false){
  const got=[],rw=[r[2],r[5],0],origLen=Math.ceil(Math.hypot(bx-ax,by-ay))+2*initialErr+8;
  function marked(){let end=-1;for(let a of got){if(a[0]>end+1)return false;end=max(end,a[1]);}return end>=D;}
  function insert(u,v){if(u>v)return;
   let n=0;while(n<got.length&&got[n][1]<u-1)n++;
   while(n<got.length&&got[n][0]<=v+1){u=min(u,got[n][0]);v=max(v,got[n][1]);got.splice(n,1);}
   got.splice(n,0,[u,v]);}
  function hs(s,x,y){
   if(s===1)return [x,D-x,y,D-y];
   return [y,(P*x/D-y)/2,(P*(L-x)/D-y)/2];
  }
  function clip(A,B,u,v){
   if(A<0&&B<0)return null;
   if(A<0)u=max(u,floor(-D*A/(B-A))-3);
   if(B<0)v=min(v,Math.ceil(D*A/(A-B))+3);
   return u<=v?[u,v]:null;
  }
  function go(src,l,p0,p1,u,v,e,ed,rem,first){
   if(marked())return;
   const s2=1-src,q0=cp(src,l,...p0),q1=cp(src,l,...p1),
     ea=e+E[l]+80, da=ed+Math.ceil(2*rw[l]*origLen/D)+40,
     K0=hs(s2,...q0),K1=hs(s2,...q1),noise=16+Math.ceil((abs(q0[0])+abs(q1[0])+abs(q0[1])+abs(q1[1]))/D);
   for(let j=0;j<K0.length;j++){const z=clip(K0[j]+ea+noise,K1[j]+ea+noise,u,v);if(!z)return;[u,v]=z;}
   if(!rem){insert(u,v);return;}
   if(!first||!noFirstEnd)for(let j=0;j<K0.length;j++){
    if(abs(K1[j]-K0[j])>da+2*noise+8)continue;
    const z=clip(-K0[j]+ea+noise,-K1[j]+ea+noise,u,v);if(z)insert(z[0],z[1]);
   }
   if(marked())return;
   go(s2,(l+1)%3,q0,q1,u,v,ea,da,rem-1,false);
   go(s2,(l+2)%3,q0,q1,u,v,ea,da,rem-1,false);
  }
  go(side,i,[ax,ay],[bx,by],0,D,initialErr,2*initialErr,steps,true);return getSet?got:marked();
 }
 function course(src,lis,p0,p1,n){
   let v=0;for(let l of lis){
    let first=true;
    if(src===0&&l===2){ // I's horizontal source side is the one joining I and jArrow.
      const j=jArrow,w=V[2],z=V[j];if((p0[0]===w[0]&&p0[1]===w[1]&&p1[0]===z[0]&&p1[1]===z[1])||
       (p1[0]===w[0]&&p1[1]===w[1]&&p0[0]===z[0]&&p0[1]===z[1]))first=false;
    }
    if(src===1&&l===2&&p0[1]===0&&p1[1]===0)first=false;
    const G=rollout(src,l,p0[0],p0[1],p1[0],p1[1],n,first,src===0?4:0,true);
    for(let [u,b] of G)if(u<=v+2&&b>=v){v=b;break;}
    if(v>=D-2)return true;
   }return false;
 }
 if(k>=6){
  let n=k<13?1:k<20?2:k<26?3:k<34?5:k<43?7:8;
  const qx=floor(V[2][0]+(D-h)*(V[jArrow][0]-V[2][0])/L),qy=floor(V[2][1]+(D-h)*(V[jArrow][1]-V[2][1])/L);
  if(blk(0,jArrow,qx,qy,r[6]+12,n,true))return 3;
  if(!rollout(0,jArrow,V[jArrow][0],V[jArrow][1],qx,qy,n,true,r[6]+12))return 3;
  if(!rollout(1,pre,0,0,h,0,n,true,r[6]+3))return 2;
  const lists=[[2],[2,0],[0,1]];
  for(let side=1;side<4;side++)if(!course(1,lists[side-1],K[side],K[(side+1)%4],n))return 2;
  for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(!(j===2&&i===jArrow)){
   if(!course(0,[i,j],V[i],V[j],n))return 3;
  }
 }
 if(k>=4){
  let nd=k<12?3:k<19?5:7,nn=k<12?4:k<18?8:16;
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j){
   let n=D-rr[j][i];if(n<D/32)continue;for(let den of [1,2]){let t=floor(n/den),x=floor(V[i][0]+t*(V[j][0]-V[i][0])/D),y=floor(V[i][1]+t*(V[j][1]-V[i][1])/D);if(blk(0,i,x,y,4,nd,true))return 3;}
  }
  for(let i=0;i<3;i++)if(blk(0,i,V[i][0],V[i][1],4,nd,true))return 3;
  if(blk(1,pre,h,0,r[6]+4,nd,true))return 2;
  for(let n=0;n<=nn;n++){let t=n*D/nn;if(t<=lo[6]&&blk(1,pre,t,0,0,nd,true))return 2;if(t>=hi[6]&&blk(1,2,t,0,0,nd,true))return 2;
   for(let [u,v,owners] of [[D,t,[2]],[t,D,[2,0]],[0,t,[0,1]]])if(owners.every(l=>blk(1,l,u,v,0,nd,true)))return 2;
  }
  for(let a of G0.edges)if(blk(0,a[2],a[0],a[1],4,nd,true)&&blk(0,a[3],a[0],a[1],4,nd,true))return 3;
 }
 if(deep>0){
  const nn=deep===1?8:16;
  for(let n=0;n<=nn;n++){let t=n*D/nn;if(t<=lo[6]&&blk(1,pre,t,0,0,deep,false))return 2;if(t>=hi[6]&&blk(1,2,t,0,0,deep,false))return 2;
   for(let [u,v,owners] of [[D,t,[2]],[t,D,[2,0]],[0,t,[0,1]]])if(owners.every(l=>blk(1,l,u,v,0,deep,false)))return 2;
  }
  if(blk(1,pre,h,0,r[6]+4,deep,false))return 2;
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
 if(k>=8&&G===G0)for(let st=0;st<2;st++){const hit=areaSuggestion(st,k>=14?2:1);if(hit)return hit;}
 if(deep>0)for(let side=0;side<2;side++){let g=G.a[side];for(let j=0;j<g.length;j++){let x=g[j][0],y=g[j][1];
  if(blk(side,0,x,y,0,deep,false)&&blk(side,1,x,y,0,deep,false)&&blk(side,2,x,y,0,deep,false))return 8+side;
 }}
 return 0;
}
function contract(a,b,mode){
 const u=floor(D*D/(P+1))-10;
 for(let it=0;it<3;it++){
  a[0]=max(a[0],a[6]+u-8);b[6]=min(b[6],b[0]-u+8);
  const d=b[0]-a[6]+12;if(d<u)return false;
  const q=D*D/9+d*(2*u-d);if(q>0)a[1]=max(a[1],floor(D/3+Math.sqrt(q))-24);
  if(!a.every((v,j)=>v<=b[j]))return false;
 } return true;
}
function linearContract(a,b,cfg,kind){
 const mode=cfg[3],sg=cfg,mid=a.map((v,i)=>floor((v+b[i])/2)),rad=mid.map((v,i)=>b[i]-v);
 const q0=leftCone(cfg[0],mid[2]),q1t=kind===2?rot(90*cfg[4],mid[5]):ch3(1,mid[5],cfg[1]),q1=kind===1&&mode===1?[q1t[1],-q1t[0]]:q1t,q2=ch3(2,0,cfg[2]);
 const Q=[q0,q1,q2],ar=[rad[2],rad[5],0],eb=ar.map(r=>4*r+40);
 const X=[[0,0,1],[D,(kind===1&&mode===1)?4:3,-1],[0,6,1]],Y=[[0,1,1],(kind===1&&mode===1)?[0,3,1]:[D,4,-1],[0,0,0]];
 const K0=Array.from({length:4},(_,k)=>[[K[k][0],0,0],[K[k][1],0,0]]),VY=[[0,6,1],[0,0,0]];
 const names=kind===2?[[2,1],[2,2],[0,3],[1,0]]:kind===0?[[2,1],[2,2],[1,0],[1,3]]:mode===0?[[2,1],[0,2],[1,3],[1,0]]:[[2,1],[1,2],[1,3],[0,0]];
 const pre=kind===2?1:(mode===0?1:0),jArrow=sg[2]===1?0:1;
 function dot(i,xx,yy){const [c,s]=Q[i];return [floor((c*xx-s*sg[i]*yy)/D),floor((s*xx+c*sg[i]*yy)/D)];}
 function np(i,e){return e===0?dot(i,0,D):dot(i,e===1?floor(P/2):-floor(P/2),-D/2);}
 const Norms=Array.from({length:3},(_,i)=>[0,1,2].map(e=>np(i,e)));
 function row(){return Array(9).fill(0);}
 function coord(t,p,k){t[0]+=k*p[0];t[p[1]+1]+=k*p[2];}
 function prop(q){let hi=q[0]+16*D;for(let j=0;j<7;j++)hi+=q[j+1]*(q[j+1]>=0?b[j]:a[j]);if(hi<0)return false;
  for(let j=0;j<7;j++){let c=q[j+1];if(c===0)continue;let bound=(c>0?b[j]:a[j])-hi/c;if(c>0)a[j]=max(a[j],floor(bound)-2);else b[j]=min(b[j],Math.ceil(bound)+2);}
  return a.every((w,i)=>w<=b[i]);}
 function trg(i,point,dir=null){
  return Norms[i].map(([nx,ny],e)=>{const t=row();t[0]=D*(eb[i]+(i===2-e?H:0));coord(t,point[0],nx);coord(t,point[1],ny);coord(t,X[i],-nx);coord(t,Y[i],-ny);
   if(dir)t[8]=nx*dir[0]+ny*dir[1];return t;});
 }
 function reach(i,j,len,sgt,avar){
  const ang=[[0,0,60],[180,0,120],[240,300,0]][i][j],[ux,uy]=dot(i,cosAt(ang),cosAt(90-ang)),out=[];
  for(const [p,u] of [[X[i],ux],[Y[i],uy]])for(const k of [1,-1]){
    const t=row();t[0]=D*(eb[i]+(k===1?0:D))+k*len*u;coord(t,p,k*D);t[8]=k*u*sgt;if(avar)t[7]+=k*u;out.push(t);
  }return out;
 }
 function ext(rows,M){
  const lower=row(),upper=row();lower[8]=D;upper[8]=-D;upper[0]=D*M;rows.push(lower,upper);const pos=[],neg=[];
  for(const p of rows)if(p[8]>0)pos.push(p);else if(p[8]<0)neg.push(p);else if(!prop(p))return false;
  for(const p of pos)for(const q of neg){let f=-q[8]/D,g=p[8]/D;const t=p.map((v,i)=>f*v+g*q[i]);if(!prop(t))return false;}
  return true;
 }
 let fixed=[];for(const [i,k] of names)fixed.push(...trg(i,K0[k]));fixed.push(...trg(pre,VY));fixed.push(...trg(0,VY),...trg(0,[X[1],Y[1]]),...trg(0,[[floor(D*D/(P+1)),6,1],[D,0,0]]),...trg(2,[X[0],[D,0,0]]),...trg(2,[X[0],[0,0,0]]));
 fixed.push(...reach(jArrow,2,L-D,0,true));
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)fixed.push(...reach(i,j,L-Math.ceil(1.415*D)-12,0,false));
 if(!fixed.every(prop))return false;
 for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(!(i===jArrow&&j===2))if(!ext([...reach(i,j,0,1,false),...reach(j,i,L,-1,false)],L+2))return false;
 const lists=kind===2?[[2],[2,0],[0,1]]:kind===0?(mode===0?[[2],[2,0,1],[1]]:[[2],[2,1],[1]]):mode===0?[[2,0],[0,1],[1]]:[[2,1],[1],[1,0]];
 for(let e=1;e<4;e++){const owners=lists[e-1],base=K0[e],dir=[[1,0],[0,1],[-1,0],[0,-1]][e];
  for(let j=0;j<owners.length-1;j++)if(!ext([...trg(owners[j],base,dir),...trg(owners[j+1],base,dir)],D))return false;
 }
 return true;
}

function nrun(cfg,depth=33,lim=1e8,offset=0){
 let lo=[0,0,-Math.ceil(.268*D),0,0,-D/2,floor(D-(2*(H+1)-D)*D/P)-4], hi=[D,D,Math.ceil(.268*D),D,D,D/2,Math.ceil(D-D*D/(P+1))+4],w=[1,1,4,1,1,4,1],stats=Array(10).fill(0),open=0,count=0,maxd=0,stack=[[lo,hi,0]],fails=[];
 while(stack.length&&count<lim){let [a,b,k]=stack.pop();count++; if((count%2000000)===0)console.log("checkpoint",cfg,count,maxd,open,stack.length);maxd=max(k,maxd);if(!contract(a,b,cfg[3])||!linearContract(a,b,cfg,2)){stats[1]++;continue;} let q=ncut(cfg,a,b,k,G0,k>=10?1:0);
 if(!q&&k>=16)q=ncut(cfg,a,b,k,G1,k>=24?2:1);
 if(!q&&k>=31)q=ncut(cfg,a,b,k,G2,2);
 stats[q]++;if(q)continue;
 if(k>=depth){open++;if(fails.length<2)fails.push([a,b]);continue;}
 let ix=0;for(let j=1;j<7;j++)if((b[j]-a[j])*w[j]>(b[ix]-a[ix])*w[ix])ix=j;
 let m=floor((a[ix]+b[ix])/2),al=a.slice(),bh=b.slice();al[ix]=bh[ix]=m;
 stack.push([a,bh,k+1],[al,b,k+1]);}
 return [count,open,maxd,stats,stack.length,fails];
}


function main(){
 const args=process.argv.slice(2),qs=args.length>0?[Number(args[0])]:[0,1,2,3],heads=args.length>1?[Number(args[1])]:sgs;
 if(args.length>2||qs.some(q=>![0,1,2,3].includes(q))||heads.some(s=>!sgs.includes(s)))throw new Error('usage: node program.js [quarter=0..3] [first determinant=+1|-1]');
 const sum=Array(10).fill(0);let all=0,open=0,count=0,dep=0;
 for(const q of qs)for(const a of heads)for(const b of sgs)for(const c of sgs){const cfg=[a,b,c,0,q],o=nrun(cfg,49,1600000);all++;count+=o[0];open+=o[1]+o[4];dep=max(dep,o[2]);o[3].forEach((v,i)=>sum[i]+=v);console.log('ROW',JSON.stringify([cfg,o[0],o[1],o[2],o[3],o[4],o[5]]));}
 console.log('TOTAL',JSON.stringify([all,count,dep,open,sum]));if(open)process.exitCode=1;
}
if(require.main===module)main();
