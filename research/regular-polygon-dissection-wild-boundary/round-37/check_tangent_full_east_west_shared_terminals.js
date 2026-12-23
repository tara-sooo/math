// Round 37: shared forward/backward switch terminals for the full (2,0,2) chronology, without a third-owner assumption.
'use strict';
// Two full east/west bars, the east label being the unique ordinary tangent.
// Mode 0: corner-free label on top, mode 1 on bottom, immediately before the rightward landing.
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
function ncut(cfg,lo,hi,k,G,deep,last=false){
 const r=lo.map((a,i)=>hi[i]-floor((a+hi[i])/2)),c=lo.map((a,i)=>hi[i]-r[i]);
 const mode=cfg[3],quarter=cfg[4],pre=(mode===0?1:0), jArrow=cfg[2]===1?0:1;
 const T=[[...V[0],c[0],c[1],...rot(90*quarter,c[2]),cfg[0]],
 [...V[1],D-c[3],D-c[4],...ch3(1,c[5],cfg[1]),cfg[1]],
 [...V[2],c[6],0,...ch3(2,0,cfg[2]),cfg[2]]];
 const E=[80+r[0]+r[1]+4*r[2],80+r[3]+r[4]+4*r[5],80+r[6]];
 const F=[[],[]];
 for(let i=0;i<3;i++){let [vx,vy,bx,by,cc,ss,sg]=T[i],A=cc,B=-sg*ss,C=ss,M=sg*cc;
 F[0].push([A,B,C,M,D*bx-A*vx-B*vy,D*by-C*vx-M*vy]);
 F[1].push([A,C,B,M,D*vx-A*bx-C*by,D*vy-B*bx-M*by]);
 }
 function dst(side,i,x,y){let z=F[side][i],u=floor((z[0]*x+z[1]*y+z[4])/D),v=floor((z[2]*x+z[3]*y+z[5])/D);return side===0?sq(u,v):tri(u,v);}
 if(dst(1,2,D,0)<-E[2]||dst(1,2,D,D)<-E[2]||dst(1,1,0,0)<-E[1]||dst(1,1,0,D)<-E[1])return 2;
 let h=c[6]; if(K.every(v=>dst(1,0,...v)<-E[0]-8))return 2;
 if(dst(1,pre,h,0)<-E[pre]-r[6])return 2;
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
 const anchors=[[lo[0],hi[0],lo[1],hi[1]],[D-hi[3],D-lo[3],D-hi[4],D-lo[4]],[lo[6],hi[6],0,0]];
 function reach(i,j){
  let z=T[i],dx=V[j][0]-V[i][0],dy=(V[j][1]-V[i][1])*z[6],xx=(z[4]*dx-z[5]*dy)/D,yy=(z[5]*dx+z[4]*dy)/D,
    ex=20+(i===2?0:4*r[i===0?2:5]),a=anchors[i],b=D;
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
 // These two actual unit square-side images are entirely in S; their inverse
 // interiors cannot be on its rim (all tips interior except the third, zero remotes).
 {const c0=cp(1,2,D,0),c1=cp(1,2,D,D),d0=cp(1,1,0,0),d1=cp(1,1,0,D),e=E[2]+E[1]+100,
   ax=cp(0,1,...c0)[0],bx=cp(0,1,...c1)[0],cx=cp(0,2,...d0)[0]-D,dx=cp(0,2,...d1)[0]-D;
  if(min(ax,bx)<-e&&max(ax,bx)>e&&min(cx,dx)<-e&&max(cx,dx)>e){
   // Each endpoint carried inward is bad by the crossing-support theorem. Only the free slot can share it.
   const ej=(ax>e?0:D),wj=(cx< -e?0:D);
   if(ej!==wj || dst(1,0,D,ej)<-E[0]||dst(1,0,0,wj)<-E[0])return 2;
  }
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

 if(packetCut(0))return 2;

 // Intersect a word's terminal facet with a globally selected true owner interval.
 const phys=[Array.from({length:3},()=>[null,null,null]),Array.from({length:4},()=>[null,null,null])];
 const tl=0===0?(mode===0?[[pre,2],[2],[2,0,1],[1]]:[[1,pre,2],[2],[2,1],[1]]):
          0===1?(mode===0?[[pre,2],[2,0],[0,1],[1]]:[[pre,2],[2,1],[1],[1,0]]):[[pre,2],[2],[2,0],[0,1]];
 for(let fe=0;fe<4;fe++)for(const l of tl[fe])phys[1][fe][l]=[0,D];
 phys[1][0][2]=[lo[6],D];if(!(0===0&&mode===1))phys[1][0][pre]=[0,hi[6]];
 const trpair=[[0,1],[0,2],[1,2]];
 for(let e=0;e<3;e++){const [i,j]=trpair[e];
  phys[0][e][i]=[0,rr[i][j]];phys[0][e][j]=[D-rr[j][i],D];
  if(j===2&&i===jArrow){phys[0][e][i][1]=min(phys[0][e][i][1],Math.ceil((L-D+hi[6]+20)*D/(L-2))+6);
   phys[0][e][j][0]=max(phys[0][e][j][0],floor((L-D+lo[6]-20)*D/(L+2))-6);}
 }
 function proj(s,e,q){if(s===1)return [q[0],q[1],D-q[0],D-q[1]][e];
  const p=V[trpair[e][0]],t=V[trpair[e][1]];
  return ((q[0]-p[0])*(t[0]-p[0])+(q[1]-p[1])*(t[1]-p[1]))*D/(L*L);
 }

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
    const fe=s2===0?j:[3,1,0,2][j],span=phys[s2][fe][l];if(!span)continue;
    let z=clip(-K0[j]+ea+noise,-K1[j]+ea+noise,u,v);if(!z)continue;const a=proj(s2,fe,q0),b=proj(s2,fe,q1),et=ea+noise+80;
    z=clip(a-span[0]+et,b-span[0]+et,z[0],z[1]);if(!z)continue;
    z=clip(span[1]-a+et,span[1]-b+et,z[0],z[1]);if(z)insert(z[0],z[1]);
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

 function course2(src,fe,labels,p0,p1,n){
  const arr=[];for(const l of labels){
   let no=true;if(src===0&&l===2){const u=trpair[fe];if(u[0]===jArrow&&u[1]===2)no=false;}
   if(src===1&&l===2&&fe===0)no=false;
   const v=rollout(src,l,...p0,...p1,n,no,src===0?4:0,true),span=phys[src][fe][l];
   arr.push(v.map(([a,b])=>[max(a,span[0]-6),min(b,span[1]+6)]).filter(([a,b])=>a<=b));
  }
  const fw=[],bw=[];let v=0;for(const a of arr){for(const [s,t] of a)if(s<=v+3&&t>=v){v=t;break;}fw.push(v);}
  if(v<D-5)return false;v=D;for(let i=arr.length-1;i>=0;i--){for(let j=arr[i].length-1;j>=0;j--){const [s,t]=arr[i][j];if(s<=v&&t>=v-3){v=s;break;}}bw[i]=v;}
  if(v>5)return false;
  for(let i=0;i<labels.length;i++){const q=phys[src][fe][labels[i]];q[0]=max(q[0],bw[i]-8);q[1]=min(q[1],fw[i]+8);}
  return true;
 }
 if(k>=9){const dep=k<15?1:k<22?2:k<29?3:k<36?4:5;
  for(let pass=0;pass<(k>=26?2:1);pass++){
   for(let e=0;e<3;e++){let [i,j]=trpair[e];if(!course2(0,e,[i,j],V[i],V[j],dep))return 3;}
   for(let e=0;e<4;e++)if(!course2(1,e,tl[e],K[e],K[(e+1)%4],dep))return 2;
  }
 }

 if(k>=7){let n=k<14?1:k<22?2:k<29?4:k<37?6:8;
  if(!rollout(1,2,D,0,D,D,n,true)||!rollout(1,1,0,0,0,D,n,true))return 2;
  const j=jArrow,qx=floor(V[2][0]+(D-h)*(V[j][0]-V[2][0])/L),qy=floor(V[2][1]+(D-h)*(V[j][1]-V[2][1])/L);
  if(blk(0,j,qx,qy,r[6]+12,n,true))return 3;
  if(!rollout(0,j,V[j][0],V[j][1],qx,qy,n,true,r[6]+12))return 3;
  if(mode===0){
    if(!rollout(1,1,0,0,h,0,n,true,r[6]+4))return 2;
    if(!course(1,[2,0,1],K[2],K[3],n))return 2;
   }else if(!course(1,[2,1],K[2],K[3],n))return 2;
   for(let f=0;f<3;f++)for(let g=f+1;g<3;g++)if(!(g===2&&f===jArrow)&&!course(0,[f,g],V[f],V[g],n))return 3;
   if(k>=18){
    for(let i of [0,1])for(let other of [(i+1)%3,(i+2)%3]){
      const reach=D-rr[other][i];if(reach<D/8)continue;
      let bx=floor(V[i][0]+reach*(V[other][0]-V[i][0])/D),by=floor(V[i][1]+reach*(V[other][1]-V[i][1])/D);
      if(!rollout(0,i,V[i][0],V[i][1],bx,by,n-1,true,6))return 3;
    }
  }
 }
 if(k>=4){
  let nd=k<12?3:k<19?5:7,nn=k<12?4:k<18?8:16;
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j){
   let n=D-rr[j][i];if(n<D/32)continue;for(let den of [1,2]){let t=floor(n/den),x=floor(V[i][0]+t*(V[j][0]-V[i][0])/D),y=floor(V[i][1]+t*(V[j][1]-V[i][1])/D);if(blk(0,i,x,y,4,nd,true))return 3;}
  }
  for(let i=0;i<3;i++)if(blk(0,i,V[i][0],V[i][1],4,nd,true))return 3;
  if(blk(1,pre,h,0,r[6]+4,nd,true))return 2;
  for(let n=0;n<=nn;n++){
   let t=n*D/nn;
   if(blk(1,2,D,t,0,nd,true)||blk(1,1,0,t,0,nd,true))return 2;
   if(blk(1,2,t,D,0,nd,true)&&blk(1,1,t,D,0,nd,true)&&(mode===1||blk(1,0,t,D,0,nd,true)))return 2;
   if(t>=hi[6]&&blk(1,2,t,0,0,nd,true))return 2;
   if(t<=lo[6]&&blk(1,1,t,0,0,nd,true)&&(mode===0||blk(1,0,t,0,0,nd,true)))return 2;
  }
  for(let a of G0.edges)if(blk(0,a[2],a[0],a[1],4,nd,true)&&blk(0,a[3],a[0],a[1],4,nd,true))return 3;
 }
 if(deep>0){
  const nn=deep===1?8:16;
  for(let n=0;n<=nn;n++){let t=n*D/nn;
   if(blk(1,2,D,t,0,deep,false)||blk(1,1,0,t,0,deep,false))return 2;
   if(t>=hi[6]&&blk(1,2,t,0,0,deep,false))return 2;
   if(t<=lo[6]&&blk(1,1,t,0,0,deep,false)&&(mode===0||blk(1,0,t,0,0,deep,false)))return 2;
   if(blk(1,2,t,D,0,deep,false)&&blk(1,1,t,D,0,deep,false)&&(mode===1||blk(1,0,t,D,0,deep,false)))return 2;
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
 const cap=(i,v)=>{b[i]=min(b[i],Math.ceil(v)+2);}, floorcap=(i,v)=>{a[i]=max(a[i],floor(v)-2);};
 for(let it=0;it<4;it++){
   if(!a.every((v,i)=>v<=b[i]))return false;
   let l0=cvCacheGet(b[5])[0],l1=cvCacheGet(a[5])[1],gap=(mode===1?a[6]+floor(D*D/(P+1))-3:0),tail=(mode===0?a[6]:0);
   let d=D-a[3],front=a[4]*l0,rear=(D-b[4])*l1;
   if(front>(d-gap)*D||rear>(d-tail)*D)return false;
   cap(3,D-gap-front/D);cap(3,D-tail-rear/D);
   cap(4,(d-gap)*D/l0);floorcap(4,D-(d-tail)*D/l1);
   if(mode===0)cap(6,d-rear/D);else cap(6,d-front/D-floor(D*D/(P+1))+3);
   let m=min(a[4]*(D-a[4]),b[4]*(D-b[4]));
   if(m>d*d-d*D*D/(P+1)+16*D)return false;
 }
 return a.every((v,i)=>v<=b[i]);
}
function linearContract(a,b,cfg,kind){
 const mode=cfg[3],sg=cfg,mid=a.map((v,i)=>floor((v+b[i])/2)),rad=mid.map((v,i)=>b[i]-v);
 const q0=rot(90*cfg[4],mid[2]),q1t=kind===2?rot(90*cfg[5],mid[5]):ch3(1,mid[5],cfg[1]),q1=kind===1&&mode===1?[q1t[1],-q1t[0]]:q1t,q2=ch3(2,0,cfg[2]);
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
 let fixed=[];for(const [i,k] of names)fixed.push(...trg(i,K0[k]));fixed.push(...trg(pre,VY));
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
 let lo=[0,0,-D/2,0,0,0,floor(D-(2*(H+1)-D)*D/P)-4], hi=[D,D,D/2,7*D/16,D,Math.ceil(.578*D),Math.ceil(D-D*D/(P+1))+4],w=[1,1,4,1,1,4,1],stats=Array(10).fill(0),open=0,count=0,maxd=0,stack=[[lo,hi,0]],fails=[];
 while(stack.length&&count<lim){let [a,b,k]=stack.pop();count++; if((count%2000000)===0)console.log("checkpoint",cfg,count,maxd,open,stack.length);maxd=max(k,maxd);if(!contract(a,b,cfg[3])||!linearContract(a,b,cfg,0)){stats[1]++;continue;} let q=ncut(cfg,a,b,k,G0,k>=10?1:0);
 if(!q&&k>=16)q=ncut(cfg,a,b,k,G1,k>=24?2:1);
 if(!q&&k>=31)q=ncut(cfg,a,b,k,G2,2);
 stats[q]++;if(q)continue;
 if(k>=depth){open++;if(fails.length<2)fails.push([a,b]);continue;}
 let ix=0;for(let j=1;j<7;j++)if((b[j]-a[j])*w[j]>(b[ix]-a[ix])*w[ix])ix=j;
 let m=floor((a[ix]+b[ix])/2),al=a.slice(),bh=b.slice();al[ix]=bh[ix]=m;
 stack.push([a,bh,k+1],[al,b,k+1]);}
 return [count,open,maxd,stats,stack.length,fails];
}


function main(){const args=process.argv.slice(2).map(Number),qs=args.length?[args[0]]:[0,1,2,3];
 if(qs.some(x=>![0,1,2,3].includes(x))||args.length>4||args.slice(1).some(x=>!sgs.includes(x)))throw Error('usage: node program.js [quarter] [sign0] [sign1] [sign2]');
 const sum=Array(10).fill(0);let count=0,dep=0,bad=0,num=0;
 for(const q of qs)for(const a of args.length>1?[args[1]]:sgs)for(const b of args.length>2?[args[2]]:sgs)for(const c of args.length>3?[args[3]]:sgs){const cfg=[a,b,c,0,q],o=nrun(cfg,52,3800000);num++;count+=o[0];bad+=o[1]+o[4];dep=max(dep,o[2]);o[3].forEach((v,i)=>sum[i]+=v);console.log('ROW',JSON.stringify([cfg,o[0],o[1],o[2],o[3],o[4],o[5]]));}
 console.log('TOTAL',JSON.stringify([num,count,dep,bad,sum]));if(bad)process.exitCode=1;
}
if(require.main===module)main();
