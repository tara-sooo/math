// Round 03: exact multiple-motion propagation, adapted from pinned Round 02.
// Round 02: exact arithmetic and geometry adapted from pinned Round 01 verifier.
function round03(){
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
  return {rat,root,zero,one,add,neg,sub,mul,eq,key,sign,fl,norm};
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
  return {V,Z,plus,minus,scale,Id,negId,R90,reflection,mm,apply,motion,transform,orthogonal,check,regular,area2,ccw,merges,multiset,exclusive,coords,eq,sign,edges,cross,dot,d2,orient,same,simple,simplify,boundary,membership,merged,congruent,transpose,inverse,forward};
 }

 const F=field([4n,0n,-12n,0n],3n,0,1,Math.sqrt(-2+4*Math.sqrt(3)/3));
 const {rat:r,root:t,add,sub,mul:m,neg,eq,sign,norm,fl,one,zero}=F;
 const X=geometry(F),{V,Z,plus,minus,scale,Id,R90,mm,transpose,apply,motion,transform,orthogonal,edges,cross,dot,d2,orient,same,simple,simplify,boundary,membership,regular,ccw,area2,check,merges,multiset,coords,congruent}=X;
 const rt3=m(r(3,4),add(m(t,t),r(2))),h=m(rt3,r(1,2)),b=add(one,h),d=m(r(2),b),L=m(t,d),u=V(0,d),v=V(m(h,d),b);
 const s=scale(plus(u,v),r(-1,2)),t2=m(t,t);
 const H=[V(2,t),V(sub(one,m(h,t)),add(rt3,m(t,r(1,2)))),V(neg(add(one,m(h,t))),sub(rt3,m(t,r(1,2))))];H.push(...H.map(p=>scale(p,r(-1))));
 const e=add(r(1,2),h);
 const D=ccw([V(r(-1,2),b),V(r(1,2),b),V(e,e),V(b,r(1,2)),V(b,r(-1,2)),V(e,neg(e)),V(r(1,2),neg(b)),V(r(-1,2),neg(b)),V(neg(e),neg(e)),V(neg(b),r(-1,2)),V(neg(b),r(1,2)),V(neg(e),e)]);
 const translate=(p,x)=>p.map(y=>plus(x,y)),lat=(i,j)=>plus(scale(u,r(i)),scale(v,r(j)));
 const HG=ccw([H[1],plus(u,H[5]),plus(v,H[3])]),DG=ccw([V(r(1,2),b),V(e,add(b,r(1,2))),V(e,sub(b,r(1,2)))]);
 const invertGap=p=>p.map(x=>minus(plus(u,v),x));
 const HG2=invertGap(HG),DG2=invertGap(DG);
 // Algebraic inverse: first take t -> -t, then conjugate w=t^2 -> -4-w.
 function inv(a){
   assert(sign(a)!==0,'zero divisor');
   const c=norm(a.c.map((x,i)=>i%2?-x:x),a.d),z=m(a,c);
   assert(z.c[1]===0n&&z.c[3]===0n,'odd term in quadratic norm');
   const y=norm([z.c[0]-4n*z.c[2],0n,-z.c[2],0n],z.d),n=m(z,y);
   assert(n.c.slice(1).every(x=>x===0n)&&n.c[0]!==0n,'invalid rational norm');
   return m(m(c,y),r(n.d,n.c[0]));
 }
 const div=(x,y)=>m(x,inv(y));
 function clip(P,Q){
   let p=ccw(P);for(const [a,b] of edges(ccw(Q))){
    if(!p.length)break;let q=[],v=minus(b,a);
    const side=x=>cross(v,minus(x,a));
    for(const [x,y] of edges(p)){
     const f=side(x),g=side(y),i=sign(f),j=sign(g);
     if(i>=0)q.push(x);
     if(i*j<0)q.push(plus(x,scale(minus(y,x),div(f,sub(f,g)))));
    }
    p=q.filter((x,i)=>!i||!same(x,q[i-1]));
    if(p.length>1&&same(p[0],p[p.length-1]))p.pop();
   }
   if(p.length<3||!sign(area2(p)))return [];
   return ccw(simplify(p));
 }
 function cover(W,P){
   assert(simple(W)&&P.every(simple),'simple polygons required');
   assert(!boundary([...P,W],[...P.map(()=>1),-1]).length,'nonzero boundary');
 }
 const T=translate(D,s),P=[],Gs=[],labels=[];
 for(const [i,j] of [[0,0],[0,1],[1,0],[1,1]]){
   const k=lat(i,j),p=clip(H,translate(D,plus(s,k)));
   assert(p.length>=3,'missing overlap');P.push(p);Gs.push(motion(Id,scale(k,r(-1))));labels.push([i,j]);
 }
 // Map CCW equilateral triangle to CCW equilateral triangle by the two unit frames.
 function frame(p){let a=minus(p[1],p[0]),b=apply(R90,a);return [[a[0],b[0]],[a[1],b[1]]];}
 const sourceGaps=[translate(DG,s),translate(DG2,s)],targetGaps=[translate(HG,lat(-1,-1)),translate(HG2,lat(-1,-1))];
 for(let i=0;i<2;i++){
   const p=sourceGaps[i],q=targetGaps[i],M=mm(frame(q),transpose(frame(p))),g=motion(M,minus(q[0],apply(M,p[0])));
   assert(orthogonal(M)&&transform(p,g).every((x,j)=>same(x,q[j])),'gap exchange invalid');
   P.push(p);Gs.push(g);labels.push('gap'+i);
 }
 const Q=P.map((p,i)=>transform(p,Gs[i]));
 assert(Gs.every(g=>orthogonal(g.m)),'isometry error');
 check(H,P);check(T,Q);

 const {forward,inverse}=X;
 const pk=x=>x.map(F.key).join(';');
 const ar=A=>A.reduce((z,p)=>add(z,area2(p)),zero);
 const normpoly=p=>{
  p=p.filter((x,i)=>!i||!same(x,p[i-1]));
  if(p.length>1&&same(p[0],p[p.length-1]))p.pop();
  if(p.length<3||sign(area2(p))===0)return null;
  return ccw(simplify(p));
 };
 function split(p,a,b){
  const v=minus(b,a),vals=p.map(x=>cross(v,minus(x,a))),ss=vals.map(sign);
  if(ss.every(x=>x>=0))return [p,null];
  if(ss.every(x=>x<=0))return [null,p];
  let A=[],B=[];
  for(let i=0;i<p.length;i++){
   const j=(i+1)%p.length,x=p[i],y=p[j],f=vals[i],g=vals[j],u=ss[i],w=ss[j];
   if(u>=0)A.push(x);if(u<=0)B.push(x);
   if(u*w<0){const z=plus(x,scale(minus(y,x),div(f,sub(f,g))));A.push(z);B.push(z);}
  }
  return [normpoly(A),normpoly(B)];
 }
 function subtract1(p,q){
  if(!clip(p,q).length)return [p];
  let t=p,out=[];
  for(const [a,b] of edges(ccw(q))){
   if(!t)break;const [i,o]=split(t,a,b);if(o)out.push(o);t=i;
  }
  return out;
 }
 const CAP=1200;
 function diff(A,B){
  let out=A;
  for(const q of B){out=out.flatMap(p=>subtract1(p,q));if(out.length>CAP)throw Error('cell cap');if(!out.length)break;}
  return out;
 }
 function unite(A){let out=[];for(const p of A){out.push(...diff([p],out));if(out.length>CAP)throw Error('cell cap');}return out;}
 const img=(A,g)=>A.map(p=>ccw(transform(p,g)));
 const pre=(A,g)=>A.map(p=>ccw(p.map(x=>inverse(g,x))));
 function jordan(A){
  const bs=boundary(A),next=new Map(),prev=new Set();
  for(let {x,y,n} of bs){if(Math.abs(n)!==1)return null;if(n<0)[x,y]=[y,x];if(next.has(pk(x))||prev.has(pk(y)))return null;next.set(pk(x),[x,y]);prev.add(pk(y));}
  if(!next.size)return null;
  const start=next.keys().next().value,poly=[];let k=start;
  do{const e=next.get(k);if(!e||poly.length>=next.size)return null;poly.push(e[0]);k=pk(e[1]);}while(k!==start);
  if(poly.length!==next.size)return null;
  const p=simplify(poly);if(!simple(p))return null;
  assert(!boundary([...A,p],[...A.map(()=>1),-1]).length,'invalid assembled polygon');
  return p;
 }
 function solve(S,T,G,limit=8,choices=[]){
  let D=G.map(g=>{assert(orthogonal(g.m),'bad motion');const p=clip(S,pre([T],g)[0]);return p.length?[p]:[];});
  const hist=[],guesses=[];
  for(let iter=0;iter<=limit;iter++){
   const I=D.map((a,i)=>img(a,G[i]));
   const ls=diff([S],D.flat()),lt=diff([T],I.flat());
   hist.push({iter,cells:D.map(a=>a.length),areas:D.map(a=>fl(ar(a))/2),uncovered:[fl(ar(ls))/2,fl(ar(lt))/2]});
   if(ls.length||lt.length)return {status:'strict-leak',hist,guesses,leakSide:ls.length?'source':'target',leak:(ls.length?ls:lt)[0]};
   if(eq(ar(D.flat()),area2(ccw(S)))&&eq(ar(I.flat()),area2(ccw(T)))){
    const p=D.map(jordan);
    if(p.every(Boolean)){check(S,p);check(T,p.map((q,i)=>transform(q,G[i])));return {status:'constructed',hist,guesses,p};}
    return {status:'non-Jordan-terminal',hist,guesses};
   }
   if(iter===limit)return {status:'iteration-cap',hist,guesses};
   const forced=D.map((a,i)=>unite([...diff(a,D.flatMap((b,j)=>i===j?[]:b)),...pre(diff(I[i],I.flatMap((b,j)=>i===j?[]:b)),G[i])]));
   const imf=forced.map((a,i)=>img(a,G[i]));
   for(let i=0;i<G.length;i++)for(let j=i+1;j<G.length;j++){
    for(const [A,B] of [[forced[i],forced[j]],[imf[i],imf[j]]])for(const p of A)for(const q of B){
     const c=clip(p,q);if(c.length)return {status:'forced-collision',hist,guesses,collision:[i,j],leak:c};
    }
   }
   let N=D.map((a,i)=>diff(diff(a,forced.flatMap((b,j)=>i===j?[]:b)),pre(imf.flatMap((b,j)=>i===j?[]:b),G[i])));
   if(N.every((a,i)=>eq(ar(a),ar(D[i])))){
    if(!choices.length)return {status:'stable-ambiguous',hist,guesses};
    const j=choices.shift();guesses.push({iter,owner:j});
    // A constructive heuristic, NOT a necessary inference: give the full allowed domain to j.
    // Any subsequent contradiction only rejects this branch.
    N=D.map((a,i)=>i===j?a:diff(diff(a,D[j]),pre(I[j],G[i])));
   }
   D=N;
  }
 }
 const enc=x=>({coeff:x.c.map(String),den:String(x.d)}),ep=p=>p.map(enc),poly=p=>p.map(ep);
 const tests=[];
 function test(name,G,limit,choices=[]){
   let res;
   try{res=solve(H,T,G,limit,[...choices]);}catch(e){res={status:'unresolved',error:String(e)};}
   const data={name,motions:G.map(g=>({matrix:g.m.map(ep),translation:ep(g.t)})),...res};
   if(res.leak)data.leak=poly(res.leak);
   if(res.p){data.pieces=res.p.map(poly);data.images=res.p.map((p,i)=>poly(transform(p,G[i])));delete data.p;}
   tests.push(data);
 }
 test('six-reference-inverse',Gs,10);
 test('six-reference-greedy',Gs,20,[0,1,2,3,4,5]);
 test('six-reverse-greedy',Gs,20,[5,4,3,2,1,0]);
 for(let i=0;i<4;i++)test('omit-translation-'+i,Gs.filter((_,j)=>i!==j),4);
 const R60=[[r(1,2),neg(h)],[h,r(1,2)]],R35=[[r(4,5),r(-3,5)],[r(3,5),r(4,5)]];
 for(const [name,R] of [['R60',R60],['R90',R90],['R35',R35]])for(const sign of [1,-1]){
   const M=sign===1?R:mm(R,X.reflection);
   const g=motion(M,plus(s,V(r(1,3),r(1,2)))),f=motion(M,minus(s,V(r(1,3),r(1,2))));
   test('three-plus-two-'+name+'-'+sign,[Gs[0],Gs[1],Gs[2],g,f],4);
 }
 const colors=['#5ca0c9','#e7aa54','#78b78b','#b783c4','#e78481','#788bd2'];
 const dec=x=>norm(x.coeff.map(BigInt),BigInt(x.den));
 const render=(test)=>{
  let svg='<svg xmlns="http://www.w3.org/2000/svg" width="620" height="300" viewBox="0 0 620 300"><rect width="620" height="300" fill="white"/><g font-family="sans-serif" fill="#263749" font-size="14"><text x="155" y="24" text-anchor="middle">Hexagon</text><text x="465" y="24" text-anchor="middle">Dodecagon</text></g>';
  const ps=[test.pieces,test.images].map(p=>p.map(q=>q.map(x=>x.map(v=>fl(dec(v))))));
  ps.forEach((pp,j)=>{const pts=pp.flat(),cx=(Math.min(...pts.map(x=>x[0]))+Math.max(...pts.map(x=>x[0])))/2,cy=(Math.min(...pts.map(x=>x[1]))+Math.max(...pts.map(x=>x[1])))/2;pp.forEach((p,i)=>{svg+='<polygon points="'+p.map(([x,y])=>[(155+j*310+(x-cx)*52).toFixed(5),(150-(y-cy)*52).toFixed(5)].join(',')).join(' ')+'" fill="'+colors[i]+'" stroke="#243447" stroke-width="1.4" stroke-linejoin="round"/>';});});
  return svg+'<text x="310" y="286" font-size="12" font-family="sans-serif" text-anchor="middle" fill="#536174">Inverse construction, exact certificate</text></svg>\n';
 };
 return {tests,svgs:Object.fromEntries(tests.filter(x=>x.status==='constructed').map(x=>[x.name,render(x)]))};
}
const result=round03();
console.log(JSON.stringify(result.tests.map(({name,status,guesses,hist,error})=>({name,status,guesses,hist,error})),null,2));
if(process.argv.includes('--write')){const fs=await import('node:fs');fs.writeFileSync(new URL('round03-exact-results.json',import.meta.url),JSON.stringify(result.tests,null,2)+'\n');for(const [name,svg] of Object.entries(result.svgs))fs.writeFileSync(new URL(name+'.svg',import.meta.url),svg);}
