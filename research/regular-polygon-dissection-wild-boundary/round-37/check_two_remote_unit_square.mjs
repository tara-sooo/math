// Two actual remote contacts, triangle (area 1) to unit square.
// node check_two_remote_unit_square.mjs [dyadic tangent cells per quadrant]
// This is a proof by positive certificates only; exhausting a depth limit FAILS.
// Floating products propose a Farkas triple; every accepted triple is checked
// exactly. All rounded input rows are formed from exact signed integer quotients.
const D=10000000,N=Number((typeof process!=='undefined'&&process.argv[2])||4096), MAXDEP=74;
if(!(N>=512&&N<=65536&&Number.isSafeInteger(N)))throw Error('angle grid');
const B=BigInt,biD=B(D), abs=x=>Math.abs(x);
function floorB(n,d){if(d<=0n)throw Error('bad denominator');return n>=0n?n/d:-((-n+d-1n)/d);}
function fdiv(n,d){return Number(floorB(B(n),B(d)));}
function cdiv(n,d){return Number(-floorB(-B(n),B(d)));}
function safe(k){if(!Number.isSafeInteger(k))throw Error('nonexact integer');return k;}
function floorFast(n,d){safe(n);safe(d);if(d<=0)throw Error('denominator');let q=Math.floor(n/d);while(safe(q*d)>n)q--;while(safe((q+1)*d)<=n)q++;return q;}
const ceilFast=(n,d)=>-floorFast(-n,d);
const A=8660254,H=13160740,L=15196713,RT=17320508;
if(!(4n*B(A)**2n<3n*biD**2n&&3n*biD**2n<4n*B(A+1)**2n&&
 B(H)**4n<3n*biD**4n&&3n*biD**4n<B(H+1)**4n&&
 3n*B(L)**4n<16n*biD**4n&&16n*biD**4n<3n*B(L+1)**4n&&
 B(RT)**2n<3n*biD**2n&&3n*biD**2n<B(RT+1)**2n))throw Error('constants');
const V=[[0,0],[L,0],[(L+1)/2,H]], n0=[[A,D/2],[-A,D/2],[0,-D]];
const neg=v=>[-v[0],-v[1]],perp=v=>[-v[1],v[0]],dot=(a,b)=>safe(a[0]*b[0]+a[1]*b[1]);
function unit(p,q){const P=B(p),Q=B(q),dd=Q*Q+P*P;return [Number(floorB(biD*(Q*Q-P*P),dd)),Number(floorB(2n*biD*P*Q,dd))];}
function row(n,h){return [n[0],n[1],safe(h)];}
const prism=n0.map((n,i)=>row(n,H+1+ceilFast(dot(n,V[i]),D)+24));
function makeRemote(i,sg,box){
 const [tl,th,xl,xh0,yl,yh0]=box, [bl,al]=unit(tl,D),[bh,ah]=unit(th,D),[b,a]=unit(tl+th,2*D);
 const Delta=bh+ah+2-H, xh=Math.min(xh0,ceilFast(safe(D*Delta-al*yl),bh));
 const top=safe(D*(bl+1)-RT*al), bot=safe(RT*bl+D*al);
 const yh=Math.min(yh0,ceilFast(safe(D*Delta-bh*xl),al),
   Number(-floorB(-B(D-xl)*B(top),B(bot))));
 if(xh<xl||yh<yl)return null;
 const n=n0[i],j=perp(n);
 const e=[0,1].map(k=>floorFast(safe(b*n[k]+sg*a*j[k]),D)),
       g=[0,1].map(k=>floorFast(safe(a*n[k]-sg*b*j[k]),D));
 const d=ceilFast(152*(th-tl),100)+32;
 return [[e,D-xl],[neg(e),xh],[g,D-yl],[neg(g),yh]]
   .map(([v,h])=>row(v,h+ceilFast(dot(v,V[i]),D)+d));
}
function anchors(qrows){
 const c=[V[2]];
 for(const W of [V[0],V[1]]){
   const U=V[2];let m=0;
   for(const g of qrows){const r=safe(dot(g,U)-(g[2]+6)*D);if(r<=0)continue;
     const d=safe(dot(g,U)-dot(g,W));
     const k=d<=0||r>=d?D:Number(floorB(biD*B(r),B(d)));
     if(k>m)m=k;
   }
   c.push([0,1].map(k=>floorFast(safe((D-m)*U[k]+m*W[k]),D)));
 }
 return c;
}
const angles=[];for(let j=0;j<N;j++){
 let n=unit(2*j+1,2*N);
 for(let k=0;k<4;k++){angles.push([n,perp(n)]);n=perp(n);}
}
const all=Array.from({length:angles.length},(_,i)=>i);
const normErr=ceilFast(D,N)+2, hErr=ceilFast(51*normErr,100)+4, pErr=ceilFast(152*normErr,100)+10;
function det(a,b){return safe(a[0]*b[1]-a[1]*b[0]);}
let proofs=0, proposals=0;
function farkas(rows){
 // 2D Helly/Farkas completeness is unnecessary: failure to find leaves a box live.
 const K=rows.length;
 for(let i=0;i<K;i++){let a=rows[i];for(let j=i+1;j<K;j++){let b=rows[j],ab=det(a,b);for(let k=j+1;k<K;k++){let c=rows[k],bc=det(b,c),ca=det(c,a);
   if(ab>=0&&bc>=0&&ca>=0){}else if(ab<=0&&bc<=0&&ca<=0){bc=-bc;ca=-ca;}else continue;
   let w=abs(ab);
   if(bc*a[2]+ca*b[2]+w*c[2]<0){proposals++;
      if(B(bc)*B(a[2])+B(ca)*B(b[2])+B(w)*B(c[2])<0n){proofs++;return true;}
   }
 }}}
 return false;
}
function contradict(qrows,C,id){
 const[n,t]=angles[id], rows=[...prism,...qrows].map(g=>row(g,g[2]-floorFast(abs(dot(g,t)),2*D)+hErr));
 for(const v of [n,t]){const s=C.map(c=>dot(v,c));const lo=Math.min(...s),hi=Math.max(...s),a=v===n?0:D/2,b=v===n?D:D/2;
   rows.push(row(v,ceilFast(lo,D)+a+pErr),row(neg(v),ceilFast(-hi,D)+b+pErr));
 }
 return farkas(rows);
}
const root=[207*D/1000,268*D/1000,0,59*D/1000,0,13*D/100], stats=[];
function run(s0,s1){
 let Bx=0,X=0,M=0,A0=proofs;
 function dfs(Q,idx,depth){
   Bx++;M=Math.max(M,depth);const a=makeRemote(0,s0,Q[0]),b=makeRemote(1,s1,Q[1]);
   if(!a||!b){X++;return;}
   const rows=[...a,...b],C=anchors(rows),live=[];
   for(const j of idx)if(!contradict(rows,C,j))live.push(j);
   if(!live.length)return;
   if(depth>=MAXDEP)throw Error('unresolved depth '+depth+' '+JSON.stringify({Q,live:live.slice(0,20)}));
   let k=-1,l=-1,width=-1;
   for(let i=0;i<2;i++)for(let j=0;j<6;j+=2){let len=Q[i][j+1]-Q[i][j],w=len*(j==0?3:1);if(len>=2&&w>width){width=w;k=i;l=j;}}
   if(k<0)throw Error('unresolved point box');
   const m=Math.floor((Q[k][l]+Q[k][l+1])/2),a0=Q.map(v=>v.slice()),b0=Q.map(v=>v.slice());
   a0[k][l+1]=m;b0[k][l]=m;dfs(a0,live,depth+1);dfs(b0,live,depth+1);
 }
 dfs([root,root],all,0);stats.push([s0,s1,Bx,X,M,proofs-A0]); 
}
for(let a of [1,-1])for(let b of [1,-1])run(a,b);
const result={N,angleCells:4*N,perSign:stats,verifiedFarkas:proofs,proposals,unresolved:0};
if(typeof console!=='undefined')console.log(JSON.stringify(result));
