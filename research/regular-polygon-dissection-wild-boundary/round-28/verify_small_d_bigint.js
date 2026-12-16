// Closed continuum checker. Usage: node verify_small_d_bigint.js 64 2500000
// Quantities in fixed unit 1/Q; c/e boxes contain REAL parameters, so contractions round OUTWARDS.
function emit(x){ if(typeof text==="function") text(x); else console.log(JSON.stringify(x)); }
function progress(x){if(typeof notify==="function") notify(x);else console.error(JSON.stringify(x));}

const Q=2**21, M=2**24;
const ff=Math.floor, cc=Math.ceil;
function divFloor(n,d){ if(d<0){n=-n;d=-d;} const N=BigInt(n),D=BigInt(d); const T=N/D; return Number(N<0n && N%D!==0n ? T-1n:T); }
function divCeil(n,d){ return -divFloor(-n,d); }
const MB=BigInt(M);
function prob(n,d){ const N=BigInt(n); return Number((MB*N*N)/BigInt(d)); }

function isqrt(n){let k=ff(Math.sqrt(n));while(k*k>n)--k;while((k+1)*(k+1)<=n)++k;return k;}
const rt=isqrt(3*Q*Q), A0=ff(3*rt/2), A1=cc(3*(rt+1)/2), SL=isqrt(A0*Q),SH=isqrt(A1*Q)+1;
const sigmaU=divCeil(5*Q,24), dl=divFloor(3*rt-5*Q,24),du=divCeil(3*(rt+1)-5*Q,24);
const tr0=[0,0,0];
function sincos(t0,t1){return [isqrt(Q*Q-t1*t1),isqrt(Q*Q-t0*t0)+1];}
function sum(a,b){return [a[0]+b[0],a[1]+b[1]];}
function dif(a,b){return [a[0]-b[1],a[1]-b[0]];}
function neg(a){return [-a[1],-a[0]];}
function muls(a,n){return n<0 ? [a[1]*n,a[0]*n]:[a[0]*n,a[1]*n];}
function half(a){return [ff(a[0]/2),cc(a[1]/2)];}
function prod(a,b){const x=a[0]*b[0],y=a[0]*b[1],z=a[1]*b[0],w=a[1]*b[1];return [ff(Math.min(x,y,z,w)/Q),cc(Math.max(x,y,z,w)/Q)];}
function sq(a){const x=a[0]*a[0],y=a[1]*a[1];return [ a[0]<=0&&a[1]>=0?0:ff(Math.min(x,y)/Q),cc(Math.max(x,y)/Q)];}
function max2(a,b){return [Math.max(a[0],b[0]),Math.max(a[1],b[1])];}
function mid(a){return ff((a[0]+a[1])/2);}
function prep(v,c){const n=v.length,u=v.map(mid),C=mid(c);let E=Math.max(C-c[0],c[1]-C),tr=[];
 for(let j=0;j<n;j++){
  E=Math.max(E,u[j]-v[j][0],v[j][1]-u[j]);
  let a=u[j],b=u[(j+1)%n],l=Math.min(a,b,C),h=Math.max(a,b,C),m=a+b+C-l-h;
  if(l===h)throw new Error("flat quantized triangle");
  tr.push([l,m,h,(m-l)*(h-l),(h-m)*(h-l)]);
 }
 return {tr,E};
}
function cdf(p,r){let f=0;for(const z of p.tr){let l=z[0],m=z[1],h=z[2];if(r<=l)continue;if(r>=h){f+=M;continue;}
 if(r<m){let t=r-l;f+=prob(t,z[3]);}else{let t=h-r;f+=M-prob(t,z[4]);}
 }return f*(12/p.tr.length);}
function low(p,loHi,up){let l=loHi+p.E,r=up-p.E;return r<=l?0:cdf(p,r)-cdf(p,l);}
function high(p,loLo,up){let l=loLo-p.E,r=up+p.E;return r<=l?0:cdf(p,r)-cdf(p,l);}
function B1(box,D){
const x=sincos(box[0],box[1]),y=prod([rt,rt+1],[box[0],box[1]]),u=half(sum(x,y)),v=half(dif(x,y));v[0]=Math.max(0,v[0]);
const p=prod([SL,SH],sincos(box[2],box[3])),q=prod([SL,SH],[box[2],box[3]]),H=half(sum(p,q)),e=[box[6],box[7]],z=sum(dif(x,H),e);
const k0=max2(x,dif(dif(muls(H,2),x),e));
let c0=Math.max(box[4],-z[1]),c1=Math.min(box[5],H[1]-ff(e[0]/2),cc((k0[1]+Math.max(-v[0],q[1]-x[0]-e[0]+D))/2));
  const pq=prod(p,q);
  const shoulder=prod(muls(u,3),[0,3*v[1]+2*D]);
  if(pq[0]>shoulder[1])return null;
  const need=divFloor(pq[0]*Q,3*u[1])-1;
  if(need>2*v[1]+e[1])c1=Math.min(c1,cc((2*H[1]-x[0]-e[0]-u[0]-need+2*v[1]+e[1])/2));
  const sx=prod([rt,rt+1],x), tx=[box[0],box[1]];
  const abs=a=>[a[0]>0?a[0]:(a[1]<0?-a[1]:0),Math.max(Math.abs(a[0]),Math.abs(a[1]))];
  const m1=abs(dif(prod(sum(sx,tx),q),muls(prod(v,p),2)));
  const m2=abs(dif(prod(dif(sx,tx),p),muls(prod(u,q),2)));
  const mm=sum(prod(prod(u,p),m1),prod(prod(v,q),m2))[0];

  const numF=sum(prod(muls(v,2),sq(p)),max2(prod(sum(sx,tx),pq),prod(muls(v,2),sq(p))));
  const denF=prod(muls(v,2),[A0,A1])[0];
  if(denF>0){
   const lim=divCeil(ceilprod(D,numF[1])*Q,denF)+1;
   if(2*(H[0]-x[1])-e[1]>lim)c0=Math.max(c0,ff((q[0]-lim)/2)-z[1]);
  }
  const uxq=prod(prod(u,sum(sx,tx)),q), numR=sum(uxq,max2(uxq,prod(prod(muls(u,2),v),p)));
  const denR=prod([rt,rt+1],q)[0];
  if(denR>0){
   const lim=divCeil(ceilprod(D,numR[1])*Q,denR)+1;
   if(2*(x[0]-H[1])-D+e[0]>lim)c0=Math.max(c0,ff((v[0]-D-lim)/2));
  }
  if(mm>0){
   const r1=divCeil(prod([0,2*D],prod(prod(u,v),[A0,A1]))[1]*Q,mm)+1;
   const r2=divCeil(prod([0,D],prod([rt,rt+1],pq))[1]*Q,mm)+1;
   if(v[0]+e[0]-D>r1&&q[0]-D>r1)c1=Math.min(c1,cc((r1-x[0]-e[0]+D+k0[1])/2));
   if(v[0]-D>r2&&q[0]-e[1]-D>r2)c1=Math.min(c1,cc((r2-x[0]+D+k0[1])/2));
  }

if(c0>c1)return null;
let c=[c0,c1],zsq=sq(z),sig=isqrt(Math.max(c0*c0,c1*c1)+sigmaU*Q)+1;
const loA=2*z[0]-D,hiA=2*z[1]-D;
const rhslo=-zsq[1]-du-ceilprod(D,sig),rhshi=-zsq[0]-dl+ceilprod(D,sig)+ceilprod(D,D);
// c(2z-D) can be bounded using monotonicity on each half; test first then shrink if c>=0.
let [lo,hi]=prod(c,[loA,hiA]);if(lo>rhshi||hi<rhslo)return null;
if(c0>=0){
 // Need loA*c<=rhshi and hiA*c>=rhslo. Floors/ceilings retain the closed parameter domain.
 if(loA>0)c1=Math.min(c1,divCeil(rhshi*Q,loA)+1);else if(loA<0)c0=Math.max(c0,divFloor(rhshi*Q,loA)-1);
 if(hiA>0)c0=Math.max(c0,divFloor(rhslo*Q,hiA)-1);else if(hiA<0)c1=Math.min(c1,divCeil(rhslo*Q,hiA)+1);
 if(c0>c1)return null;
}
return {x,u,v,p,q,H,c:[c0,c1],e};
}
function ceilprod(a,b){return cc(a*b/Q);}
function test(B,D,prev,testCap=38){
 const x=B.x,u=B.u,v=B.v,p=B.p,q=B.q,H=B.H,c=B.c,e=B.e;
 const P=prep([[0,0],neg(v),neg(sum(v,x)),muls(x,-2),neg(sum(u,x)),neg(u)],neg(x));
 const T=prep([e,dif(e,q),dif(dif(e,p),q),dif(e,p)],dif(e,H));
 const rL=x[0]+c[0], rU=x[1]+c[1], lim=rL-D;
 let best=0,bestW=prev,margin=168;
 function f(w){
  if(w>lim)return false;
  let l0=w-2*rU,l1=w-2*rL,r=-w;
  let vl=low(P,l1,r)-high(T,l0,r+D);if(vl>margin)return true;
  let v2=low(T,l1,r)-high(P,l0-D,r);if(v2>margin)return true;
  let v3=low(T,l1+D,r)-high(P,l0,r);if(v3>margin)return true;
  let v4=low(P,l1,r-D)-high(T,l0,r);if(v4>margin)return true;
  let m=Math.max(vl,v2,v3,v4);if(m>best){best=m;bestW=w;}
  return false;
 }
 if(f(prev))return [true,prev,0];
 // Essential height radii and relative-height grid; every success is one robust inequality.
 const rs=mid(x)+mid(c), e0=mid(e), kk=[0,mid(v),mid(u),mid(x),mid(q),mid(p),mid(H),2*mid(c),2*mid(c)+mid(x),-D];
 for(const k of kk){if(f(k))return [true,k,0];if(f(k+D))return [true,k+D,0];if(f(k-D))return [true,k-D,0];}
 for(let i=1;i<=testCap;i++){let w=rs-ff(i*Q/32);if(f(w))return [true,w,0];}
 return [false,bestW,best];
}
function solve(den,maxBoxes=1000000,logAt=500000) {
 const D=divCeil(Q,den),b=[0,Q/2,0,isqrt(Q*Q/2)+1,-cc(D/2),divCeil(23*Q,20),0,D,0];
 let st=[b],done=0,leaf=0,empty=0,failed=0,maxDepth=0;
 while(st.length && done<maxBoxes){
  let bx=st.pop(); done++;
  if(done%logAt===0)progress({done,leaf,left:st.length,empty,D});
  const B=B1(bx,D);if(!B){leaf++;empty++;continue;}
  bx[4]=B.c[0];bx[5]=B.c[1];
  const [ok,hint]=test(B,D,bx[8]); if(ok){leaf++;continue;}
  let w=[(bx[1]-bx[0])*2.2,(bx[3]-bx[2])*2.4,(bx[5]-bx[4])*1.7,(bx[7]-bx[6])*1.3];
  const k=w.indexOf(Math.max(...w))*2;
  if(bx[k]>=bx[k+1]||Math.max(...w)<3){failed++;emit({unresolved:bx.slice(0,8).map(a=>a/Q),D});break;}
  const a=bx.slice(),c=bx.slice(),m=ff((bx[k]+bx[k+1])/2);a[k+1]=m;c[k]=m;a[8]=c[8]=hint;st.push(c,a);
  if(st.length>maxDepth)maxDepth=st.length;
 }
 return {den,Q,D,done,leaf,empty,failed,pending:st.length,maxDepth};
}

if(typeof process!=="undefined" && process.argv){
  const ans=solve(Number(process.argv[2]||64),Number(process.argv[3]||2500000));
  emit(ans); if(ans.pending||ans.failed) process.exitCode=1;
}
