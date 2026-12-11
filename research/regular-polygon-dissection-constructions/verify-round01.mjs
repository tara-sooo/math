// Exact reconstruction, boundary-chain and merge certificate. Node.js >=18; no dependencies.
function round01() {
 const abs=x=>x<0n?-x:x, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;};
 const assert=(x,msg)=>{if(!x)throw Error(msg)};
 function field(relC,relD,L,H,approx){
  function norm(c,d=1n){c=c.map(BigInt);d=BigInt(d);if(d<0n){d=-d;c=c.map(x=>-x)}let g=c.reduce((a,b)=>gcd(a,b),d);return {c:c.map(x=>x/g),d:d/g}}
  const rat=(n,d=1)=>norm([n,0,0,0],d), root=norm([0,1,0,0]), zero=rat(0),one=rat(1);
  const add=(a,b)=>norm(a.c.map((x,i)=>x*b.d+b.c[i]*a.d),a.d*b.d);
  const neg=a=>norm(a.c.map(x=>-x),a.d), sub=(a,b)=>add(a,neg(b));
  function mul(a,b){let z=Array(7).fill(0n),d=a.d*b.d;for(let i=0;i<4;i++)for(let j=0;j<4;j++)z[i+j]+=a.c[i]*b.c[j];for(let k=6;k>=4;k--){let t=z[k];z=z.map(x=>x*relD);d*=relD;for(let j=0;j<4;j++)z[k-4+j]+=t*relC[j];z[k]=0n;}return norm(z.slice(0,4),d);}
  const eq=(a,b)=>a.d===b.d&&a.c.every((x,i)=>x===b.c[i]);
  const key=a=>a.c.join(',')+'/'+a.d;
  const D=1n<<64n;let l=BigInt(L)*D,u=BigInt(H)*D;
  const p=x=>relD*x**4n-relC.reduce((sum,c,i)=>sum+c*x**BigInt(i)*D**BigInt(4-i),0n);
  assert(p(l)<0n&&p(u)>0n,'root bracket');while(u-l>1n){let m=(l+u)/2n;if(p(m)<0n)l=m;else u=m;}
  const powers=x=>[0,1,2,3].map(i=>x**BigInt(i)*D**BigInt(3-i)), lp=powers(l),up=powers(u);
  const cache=new Map();
  function sign(a){if(a.c.every(x=>!x))return 0;const k=key(a);if(cache.has(k))return cache.get(k);
   let lo=0n,hi=0n;for(let i=0;i<4;i++){const c=a.c[i];lo+=c*(c>=0n?lp[i]:up[i]);hi+=c*(c>=0n?up[i]:lp[i]);}
   assert(lo>0n||hi<0n,'increase exact root bracket precision: '+k);let s=lo>0n?1:-1;cache.set(k,s);return s;}
  const fl=a=>a.c.reduce((s,c,i)=>s+Number(c)*approx**i,0)/Number(a.d);
  return {rat,root,zero,one,add,neg,sub,mul,eq,key,sign,fl};
 }
 function geometry(F){
  const {rat:r,zero,one,add,sub,neg,mul,eq,sign,key,fl}=F;
  const V=(x,y)=>[typeof x==='object'?x:r(x),typeof y==='object'?y:r(y)], Z=V(0,0);
  const plus=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],minus=(a,b)=>[sub(a[0],b[0]),sub(a[1],b[1])],scale=(a,b)=>a.map(x=>mul(x,b));
  const dot=(a,b)=>add(mul(a[0],b[0]),mul(a[1],b[1])),cross=(a,b)=>sub(mul(a[0],b[1]),mul(a[1],b[0]));
  const d2=(a,b)=>dot(minus(a,b),minus(a,b)),orient=(a,b,c)=>sign(cross(minus(b,a),minus(c,a)));
  const pk=a=>a.map(key).join(';'),same=(a,b)=>pk(a)===pk(b);
  const edges=p=>p.map((v,i)=>[v,p[(i+1)%p.length]]),area2=p=>edges(p).reduce((s,[a,b])=>add(s,cross(a,b)),zero);
  const ccw=p=>sign(area2(p))>0?p:[...p].reverse();
  const on=(a,b,x)=>orient(a,b,x)===0&&sign(dot(minus(x,a),minus(x,b)))<=0;
  function intersects(a,b,c,d){const s=orient(a,b,c),t=orient(a,b,d),u=orient(c,d,a),v=orient(c,d,b);return (s*t<0&&u*v<0)||on(a,b,c)||on(a,b,d)||on(c,d,a)||on(c,d,b);}
  function simple(p){if(p.length<3||new Set(p.map(pk)).size!==p.length||!sign(area2(p)))return false;const e=edges(p);for(let i=0;i<e.length;i++){let a=p[i],b=p[(i+1)%p.length],c=p[(i+2)%p.length];if(!orient(a,b,c)&&sign(dot(minus(b,a),minus(c,b)))<=0)return false;for(let j=i+1;j<e.length;j++){if(j===i+1||(i===0&&j===e.length-1))continue;if(intersects(...e[i],...e[j]))return false;}}return true;}
  function simplify(p){p=[...p];let changed=true;while(changed){changed=false;for(let i=0;i<p.length&&p.length>=3;i++){const a=p[(i+p.length-1)%p.length],b=p[i],c=p[(i+1)%p.length];if(on(a,c,b)){p.splice(i,1);changed=true;break;}}}return p;}
  function boundary(polys,weights=polys.map(()=>1)){
   const pts=[...new Map(polys.flat().map(p=>[pk(p),p])).values()];const atoms=new Map();
   polys.forEach((p,j)=>{for(const [a,b] of edges(ccw(p))){const v=minus(b,a);let cuts=pts.filter(x=>on(a,b,x));cuts.sort((x,y)=>sign(dot(minus(x,y),v)));for(let i=1;i<cuts.length;i++){let x=cuts[i-1],y=cuts[i],kx=pk(x),ky=pk(y),w=weights[j];if(kx>ky){[x,y]=[y,x];[kx,ky]=[ky,kx];w=-w;}const k=kx+'|'+ky;if(!atoms.has(k))atoms.set(k,{x,y,n:0});atoms.get(k).n+=w;}}});
   return [...atoms.values()].filter(e=>e.n);
  }
  function regular(p){if(!simple(p))return false;let e=edges(ccw(p)).map(([a,b])=>minus(b,a));let d=dot(e[0],e[0]),c=cross(e[0],e[1]),g=dot(e[0],e[1]);return sign(c)>0&&e.every((v,i)=>eq(dot(v,v),d)&&eq(cross(v,e[(i+1)%e.length]),c)&&eq(dot(v,e[(i+1)%e.length]),g));}
  const Id=[[one,zero],[zero,one]],negId=[[neg(one),zero],[zero,neg(one)]],R90=[[zero,neg(one)],[one,zero]],reflection=[[neg(one),zero],[zero,one]];
  const transpose=m=>[[m[0][0],m[1][0]],[m[0][1],m[1][1]]],apply=(m,v)=>m.map(row=>dot(row,v)),mm=(a,b)=>a.map(row=>transpose(b).map(col=>dot(row,col)));
  function orthogonal(m){return mm(transpose(m),m).every((row,i)=>row.every((x,j)=>eq(x,Id[i][j])))}
  const motion=(m,t)=>({m,t}),forward=(g,x)=>plus(apply(g.m,x),g.t),inverse=(g,y)=>apply(transpose(g.m),minus(y,g.t));
  const transform=(p,g)=>p.map(x=>forward(g,x));
  function check(W,P){assert(regular(W),'not a regular polygon');assert(P.every(simple),'non-Jordan piece');assert(boundary([...P,W],[...P.map(()=>1),-1]).length===0,'nonzero exact boundary chain');}
  function merged(p,q){const b=boundary([p,q]);if(b.some(e=>Math.abs(e.n)!==1))return null;const next=new Map(),inDeg=new Map();for(let {x,y,n} of b){if(n<0)[x,y]=[y,x];if(next.has(pk(x)))return null;next.set(pk(x),[x,y]);inDeg.set(pk(y),(inDeg.get(pk(y))||0)+1);}
   if(!b.length||[...next.keys()].some(k=>inDeg.get(k)!==1))return null;let start=next.keys().next().value,k=start,poly=[];do{const [x,y]=next.get(k);poly.push(x);k=pk(y);if(poly.length>b.length)return null;}while(k!==start);if(poly.length!==b.length)return null;poly=simplify(poly);return simple(poly)?poly:null;}
  function congruent(p,q){p=simplify(p);q=simplify(q);let n=p.length;if(q.length!==n)return false;for(const dir of [1,-1])for(let k=0;k<n;k++){let ok=true;for(let i=0;i<n&&ok;i++)for(let j=i+1;j<n;j++)if(!eq(d2(p[i],p[j]),d2(q[(k+dir*i+n)%n],q[(k+dir*j+n)%n]))){ok=false;break;}if(ok)return true;}return false;}
  function merges(P){const a=[];for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){let q=merged(P[i],P[j]);if(q)a.push({pair:[i,j],pieces:[q,...P.filter((_,k)=>k!==i&&k!==j)]});}return a;}
  function multiset(P,Q){let unused=[...Q];for(const p of P){let i=unused.findIndex(q=>congruent(p,q));if(i<0)return false;unused.splice(i,1);}return !unused.length;}
  function membership(W,x){let signs=edges(ccw(W)).map(([a,b])=>orient(a,b,x));return signs.every(x=>x>0)?1:signs.some(x=>x<0)?-1:0;}
  function exclusive(S,T,G,claims){return claims.map(([side,i,x,y])=>{let p=V(r(x[0],x[1]),r(y[0],y[1])),A=side==='S'?S:T,B=side==='S'?T:S;assert(membership(A,p)===1,'witness not strictly inside');let z=G.map(g=>membership(B,side==='S'?forward(g,p):inverse(g,p)));assert(z.every((v,j)=>v===(i===j?1:-1)),'exclusive witness failure '+side+i+': '+z);return {side,motion:i,point:[x.join('/'),y.join('/')]};});}
  const coords=p=>p.map(v=>v.map(fl));
  return {V,Z,plus,minus,scale,Id,negId,R90,reflection,mm,apply,motion,transform,orthogonal,check,regular,area2,ccw,merges,multiset,exclusive,coords,eq,sign};
 }
 const F=field([-1n,0n,10n,0n],1n,3,4,Math.sqrt(2)+Math.sqrt(3));
 const r=F.rat,a=F.root,m=F.mul,add=F.add,sub=F.sub,neg=F.neg;
 const pow3=m(m(a,a),a),r2=m(sub(pow3,m(r(9),a)),r(1,2)),r3=m(sub(m(r(11),a),pow3),r(1,2)),h=m(r3,r(1,2));
 const X=geometry(F);
 function make36(){const {V,Z,plus,minus,Id,negId,motion}=X;
  const A=V(-1,0),B=V(r(-1,2),h),C=V(r(1,2),h),D=V(1,0),E=V(r(1,2),neg(h)),F=V(r(-1,2),neg(h)),O=Z,G=V(sub(h,r(1,2)),h),H=V(sub(r(1),h),neg(h)),J=V(m(add(r(1),r3),r(1,4)),m(sub(r3,r(3)),r(1,4))),I=V(r(-1,2),0);
  const U=V(r3,r3),R=V(m(add(r(3),r3),r(1,2)),m(sub(r3,r(3)),r(1,2))),K=minus(plus(U,J),D);
  const S=[A,B,C,D,E,F],T=[Z,U,R],P=[[A,B,O],[B,G,J,I,O],[G,C,D,J],[A,I,J,H,F],[D,E,H]];
  const Gs=[motion(Id,minus(K,B)),motion(Id,minus(R,J)),motion(negId,plus(U,J)),motion(negId,J),motion(Id,minus(K,D))];
  const claims=[['T',0,[7,5],[4,5]],['T',1,[43,20],[-9,20]],['T',2,[5,3],[3,2]],['T',3,[3,5],[1,5]],['T',4,[17,20],[7,10]]];
  return {id:'3-6',geo:X,F:globalField(),S,T,P,Gs,claims};
 }
 function globalField(){return F;}
 function make46(){const F=field([27n,0n,0n,0n],4n,1,2,Math.sqrt(3*Math.sqrt(3)/2)),r=F.rat,a=F.root,m=F.mul,add=F.add,sub=F.sub,neg=F.neg,r3=m(m(a,a),r(2,3)),h=m(r3,r(1,2)),z=sub(r(3),m(r3,a)),geo=geometry(F),{V,Id,motion}=geo;
  const A=V(0,a),B=V(1,a),C=V(a,a),D=V(a,0),E=V(sub(a,z),0),J=V(sub(r(1),z),0),K=V(0,0),P=V(r(3,2),sub(a,h)),W=V(sub(r(3,2),z),h);
  const S=[A,C,D,K],T=[V(0,m(r(2),h)),V(1,m(r(2),h)),V(r(3,2),h),V(1,0),V(0,0),V(r(-1,2),h)],pieces=[[A,B,P],[B,C,P],[A,W,J,K],[C,D,E],[J,W,P,E]];
  const Gs=[V(0,sub(m(r(2),h),a)),V(r(-3,2),sub(h,a)),V(z,0),V(sub(z,a),0),V(sub(z,r(3,2)),h)].map(t=>motion(Id,t));
  const claims=[['T',0,[79,100],[167,100]],['S',1,[29,25],[303,200]],['T',2,[47,50],[3,50]],['T',3,[4,25],[1,20]],['S',4,[31,25],[1,10]]];
  return {id:'4-6',geo,F,S,T,P:pieces,Gs,claims};
 }
 function make412(){const {V,Z,plus,minus,scale,Id,R90,reflection,mm,apply,motion,transform}=X;
  const b=add(r(1),h),A=m(m(add(r(3),r3),r2),r(1,4)),u=m(m(add(r(1),r3),r2),r(1,4)),t=m(r2,r(1,2)),d=add(r(1,2),h);
  const S=[V(neg(A),A),V(A,A),V(A,neg(A)),V(neg(A),neg(A))],P0=[S[0],S[1],V(u,u),V(0,t),V(neg(u),u)];
  const Rs=[Id,R90,mm(R90,R90),mm(mm(R90,R90),R90)],P=Rs.map(R=>transform(P0,motion(R,Z)));
  P.push([V(neg(t),0),V(0,neg(t)),V(neg(u),neg(u))],[V(neg(t),0),V(neg(u),u),V(0,t),V(u,u),V(t,0),V(u,neg(u)),V(0,neg(t))]);
  const T=[V(r(-1,2),b),V(r(1,2),b),V(d,d),V(b,r(1,2)),V(b,r(-1,2)),V(d,neg(d)),V(r(1,2),neg(b)),V(r(-1,2),neg(b)),V(neg(d),neg(d)),V(neg(b),r(-1,2)),V(neg(b),r(1,2)),V(neg(d),d)];
  const r6=m(r2,r3),c=m(sub(r6,r2),r(1,4)),s=m(add(r6,r2),r(1,4)),R75=[[c,neg(s)],[s,c]],R255=R75.map(row=>row.map(neg)),R45=[[t,neg(t)],[t,t]],invR=k=>Rs[(4-k)%4];
  const M=[R255,mm(R75,invR(1)),mm(mm(reflection,R255),invR(2)),mm(mm(reflection,R75),invR(3))],starts=[T[0],T[8],T[1],T[5]];
  const Gs=M.map((R,k)=>motion(R,minus(starts[k],apply(R,P[k][0]))));
  Gs.push(motion(R45,V(0,add(b,r(1,2)))),motion(R45,V(0,sub(r(1,2),b))));
  const claims=[['S',1,[-4,3],[17,20]],['S',3,[36,25],[-107,100]],['T',4,[0,1],[179,100]],['T',5,[0,1],[-179,100]]];
  return {id:'4-12',geo:X,F,S,T,P,Gs,claims};
 }
 const summary=[],svgs={};
 for(const D of [make36(),make46(),make412()]){
  const {geo:g,S,T,P,Gs,claims,id,F}=D;assert(Gs.every(x=>g.orthogonal(x.m)),'nonisometric motion');
  const Q=P.map((p,i)=>g.transform(p,Gs[i]));g.check(S,P);g.check(T,Q);assert(g.eq(g.area2(g.ccw(S)),g.area2(g.ccw(T))),'area mismatch');
  const A=g.merges(P),B=g.merges(Q),matches=[];for(const a of A)for(const b of B)if(g.multiset(a.pieces,b.pieces))matches.push([a.pair,b.pair]);
  const witnesses=g.exclusive(S,T,Gs,claims);
  summary.push({id,pieces:P.length,exactBoundary:true,exactIsometries:true,sourceMerges:A.map(x=>x.pair),targetMerges:B.map(x=>x.pair),mergeMatches:matches,witnesses});
  const colors=['#62a5c9','#e3a84d','#72b78b','#bc80bd','#ec807a','#8594d9'];
  const ps=[P,Q].map(ps=>ps.map(g.coords));let all=ps.flat(2),xmin=Math.min(...all.map(x=>x[0])),xmax=Math.max(...all.map(x=>x[0])),ymin=Math.min(...all.map(x=>x[1])),ymax=Math.max(...all.map(x=>x[1]));
  let w=300,h=280,sc=Math.min(245/(xmax-xmin),220/(ymax-ymin)),svg=`<svg xmlns="http://www.w3.org/2000/svg" width="600" height="310" viewBox="0 0 600 310"><rect width="600" height="310" fill="white"/><g font-family="sans-serif" font-size="15" fill="#243447"><text x="150" y="24" text-anchor="middle">Source</text><text x="450" y="24" text-anchor="middle">Target</text></g>`;
  ps.forEach((pp,j)=>{let pts=pp.flat(),xx=(Math.min(...pts.map(v=>v[0]))+Math.max(...pts.map(v=>v[0])))/2,yy=(Math.min(...pts.map(v=>v[1]))+Math.max(...pts.map(v=>v[1])))/2;pp.forEach((p,i)=>{const v=p.map(([x,y])=>[150+300*j+(x-xx)*sc,160-(y-yy)*sc]);svg+=`<polygon points="${v.map(p=>p.map(x=>x.toFixed(4)).join(',')).join(' ')}" fill="${colors[i]}" stroke="#263749" stroke-width="1.5" stroke-linejoin="round"/>`;});});
  svg+=`<text x="300" y="297" text-anchor="middle" font-family="sans-serif" font-size="12" fill="#536174">Known ${id} construction · ${P.length} pieces · algebraic coordinates, schematic rendering</text></svg>\n`;
  svgs[id]=svg;
 }
 return {summary,svgs};
}
const result=round01();
console.log(JSON.stringify(result.summary,null,2));
if(process.argv.includes('--svg')){ const fs=await import('node:fs'); for(const [id,svg] of Object.entries(result.svgs))fs.writeFileSync(new URL(id+'.svg',import.meta.url),svg); }
