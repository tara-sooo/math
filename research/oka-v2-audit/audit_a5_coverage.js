// Independent D2xA5 full finite-model audit. Inputs are archived DATA only.
// Run node audit_a5_coverage.js partial.json terminal.json
// Exact sign in Q(a), a^4=3; integer coefficients bounded by the 9 rows.
"use strict";
const ck=(v,m)=>{if(!v)throw Error(m)};
const N=18, all=Array.from({length:N},(_,i)=>i), S=new Set([8,11,14,17]);
const E=Array.from({length:12},(_,i)=>[i,i<6?(i+1)%6:6+(i-5)%6]).concat([[13,12],[12,14],[13,14],[16,15],[15,17],[16,17]]);
const row=[0,0,1,1,2,2,3,3,4,5,5,6,7,7,7,8,8,8];
const sign=all.map(i=>i===14||i===17?-1:1), W=[4,6,4,6,4,6,-3,-6,-3,-3,-6,-3,6,0,0,-6,0,0], leaves=new Set([0,2,4,6,8,9,11]);
const P=[2,2,2,0,0,0,0,0,0],Q=[0,0,0,1,1,1,1,0,0];
const mod=(x,n)=>(x%n+n)%n;
const pairKey=m=>m.map(([u,v])=>18*Math.min(u,v)+Math.max(u,v)).sort((a,b)=>a-b).join(",");
const unkey=k=>k.split(",").map(x=>[Math.floor(+x/18),+x%18]);
function algebraicSign(p,q){
 if(!q)return Math.sign(p);if(!p)return Math.sign(q);
 if(p*q>0)return Math.sign(p);
 let v=BigInt(p)**4n-3n*BigInt(q)**4n;
 return Math.sign(p)*(v>0n?1:v<0n?-1:0)
}
// Partial grouping: recursively pair the smallest remaining special with
// every unused label. Each full matching has exactly one partial group.
function partialGroups(){
 let tested=0,passing=[],mass=0;
 const z=[0,0,0,0],a=[0,0,0,1],X=[1,0,0,0],Y=[0,1,0,0],two=[0,0,2,0],D=[0,0,15,0];
 const mul=(k,v)=>v.map(x=>k*x),sub=(u,v)=>u.map((x,i)=>x-v[i]);
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const norm=v=>{let g=v.reduce(gcd,0)||1;return v.map(x=>x/g)};
 const specials=new Map([[8,a],[11,a],[14,X],[17,Y]]);
 const sums=[[[0,1],two],[[2,3],two],[[4,5],two],[[6,7],a],[[9,10],a],[[12,13],X],[[15,16],Y]];
 function feasible(rows){
  for(let dim=0;dim<2;dim++){
   const pos=rows.filter(r=>r[0][0]>0),neg=rows.filter(r=>r[0][0]<0),zero=rows.filter(r=>r[0][0]===0),next=new Map;
   function put(v,strict){
    v=norm(v);if(v.slice(0,-2).every(x=>!x)){const s=algebraicSign(...v.slice(-2));return s>0||s===0&&!strict}
    const k=v.join(",");next.set(k,[v,strict||!!next.get(k)?.[1]]);return true
   }
   for(const [v,s] of zero)if(!put(v.slice(1),s))return false;
   for(const [p,ps] of pos)for(const [n,ns] of neg)if(!put(sub(mul(p[0],n.slice(1)),mul(n[0],p.slice(1))),ps||ns))return false;
   rows=[...next.values()]
  }return true
 }
 function test(m,left){
  tested++;let val=new Map(specials),rows=[];
  const ge=(v,s=false)=>rows.push([v,s]),eq=v=>{ge(v);ge(mul(-1,v))};
  for(const [u,v] of m){if(val.has(u)&&val.has(v))eq(sub(val.get(u),val.get(v)));else if(val.has(u))val.set(v,val.get(u));else val.set(u,val.get(v))}
  for(const v of [X,Y]){ge(v,true);ge(sub(D,mul(8,v)))}
  for(const [group,total] of sums){let r=total,n=0;for(const e of group)if(val.has(e))r=sub(r,val.get(e));else n++;
   if(n===0)eq(r);else{ge(r,true);ge(sub(mul(n,D),mul(8,r)))}
  }
  let k=1;for(let i=left.length-1;i>0;i-=2)k*=i;mass+=k;
  if(feasible(rows))passing.push(pairKey(m))
 }
 function go(left,m){const u=left.find(x=>S.has(x));if(u===undefined){test(m,left);return}
  for(const v of left)if(v!==u)go(left.filter(x=>x!==u&&x!==v),[...m,[u,v]])}
 go(all,[]);ck(tested===25119&&mass===34459425,"partial partition");
 return {tested,mass,passing}
}
function group(){
 const g=[];
 for(let t=0;t<6;t+=2)for(const td of [1,-1])for(const s of [0,3])for(const sd of [1,-1])for(const f of [0,1])for(const h of [0,1]){
  const v=all.map(i=>i<6?mod(t+td*i,6):i<12?6+mod(s+(sd===1?i-6:8-i),6):i);
  if(f)[v[13],v[14]]=[v[14],v[13]];if(h)[v[16],v[17]]=[v[17],v[16]];
  const p=[],flip=[];
  for(const [a,b] of E){let j=E.findIndex(([x,y])=>x===v[a]&&y===v[b]||y===v[a]&&x===v[b]);ck(j>=0,"edge action");p.push(j);flip.push(+(E[j][0]!==v[a]))}
  ck([...S].every(i=>S.has(p[i])),"special invariance");
  // Row permutations preserve RHS and incidence signs.
  const rp=new Map;
  for(let i=0;i<N;i++){const u=row[i],w=row[p[i]];if(rp.has(u))ck(rp.get(u)===w,"row permutation");rp.set(u,w);ck(sign[i]===sign[p[i]]&&P[u]===P[w]&&Q[u]===Q[w],"length invariance")}
  ck(new Set(rp.values()).size===9,"row bijection");
  ck(W.every((w,i)=>W[v[i]]===w)&&[...leaves].every(i=>leaves.has(v[i])),"leaf invariance");
  g.push({p,flip})
 }
 const gs=new Set(g.map(z=>z.p.join(",")));ck(gs.size===96,"group cardinality");
 for(const a of g)for(const b of g)ck(gs.has(a.p.map(i=>b.p[i]).join(",")),"group closure");
 return g
}
// Solve a signed row system by computing a basis of its left nullspace
// (signed-graph components); deletion of a column detects fixed coordinates.
// No historical matching generator or rank solver called.
const typ=all.map(i=>2*row[i]+ +(sign[i]<0)),cache=new Map;
function viable(m){
 const k=m.map(([u,v])=>18*Math.min(typ[u],typ[v])+Math.max(typ[u],typ[v])).sort((a,b)=>a-b).join(",");
 if(cache.has(k))return cache.get(k);
 function kernel(skip){
  const adj=Array.from({length:9},()=>[]);
  for(let j=0;j<m.length;j++)if(j!==skip){let [a,b]=m[j],u=row[a],v=row[b],d=-sign[a]*sign[b];adj[u].push([v,d]);adj[v].push([u,d])}
  const val=new Int8Array(9),ret=[];
  for(let s=0;s<9;s++)if(!val[s]){
   let stack=[s],component=[],bad=false;val[s]=1;
   while(stack.length){let u=stack.pop();component.push(u);for(const [v,d] of adj[u]){const w=d*val[u];if(!val[v]){val[v]=w;stack.push(v)}else if(val[v]!==w)bad=true}}
   if(!bad){let x=new Int8Array(9),p=0,q=0;for(const u of component){x[u]=val[u];p+=P[u]*val[u];q+=Q[u]*val[u]}ret.push({x,p,q})}
  }return ret
 }
 let ok=kernel(-1).every(z=>!z.p&&!z.q);
 for(let j=0;j<9&&ok;j++){const [u,v]=m[j];for(const z of kernel(j)){const c=sign[u]*z.x[row[u]]+sign[v]*z.x[row[v]];if(c&&algebraicSign(z.p,z.q)*Math.sign(c)<=0){ok=false;break}}}
 cache.set(k,ok);return ok
}
function audit(part,archive){
 const groups=partialGroups();const published=new Set(part.kept.map(k=>pairKey(k.split(",").map(s=>s.split("-").map(Number)))));
 ck(groups.passing.length===published.size&&groups.passing.every(k=>published.has(k)),"partial group key mismatch");
 const G=group(),todo=new Set(groups.passing),reps=[];
 for(const k of groups.passing)if(todo.has(k)){
  const m=unkey(k),orbit=new Set,stab=[];
  for(const z of G){let x=pairKey(m.map(([u,v])=>[z.p[u],z.p[v]]));ck(published.has(x),"group orbit");orbit.add(x);if(x===k)stab.push(z)}
  ck(orbit.size*stab.length===96,"orbit/stabilizer");
  for(const x of orbit)todo.delete(x);reps.push({m,stab})
 }
 const canonical=(m,b)=>G.map(z=>m.map(([u,v],i)=>36*Math.min(z.p[u],z.p[v])+2*Math.max(z.p[u],z.p[v])+(((b>>i)&1)^z.flip[u]^z.flip[v])).sort((a,b)=>a-b).join(",")).sort()[0];
 const expected=new Map;
 for(const r of archive.rows){const m=r.key.map(x=>x.slice(0,2)),b=r.key.reduce((v,p,i)=>v|(p[2]<<i),0),k=canonical(m,b);ck(!expected.has(k),"archive orbit duplicate");expected.set(k,r.kind)}
 // Union-find over the 18 local join vertices. Parallel edges/loops retained
 // by considering both endpoint matches; the contour components are cycles.
 const par=new Int8Array(18),cnt=new Int8Array(18),weight=new Int8Array(18),tm=new Int8Array(18);
 function find(i){while(par[i]!==i){par[i]=par[par[i]];i=par[i]}return i}
 function join(a,b){par[find(a)]=find(b)}
 function leaf(m,b){
  for(let i=0;i<18;i++){par[i]=i;cnt[i]=weight[i]=tm[i]=0}
  for(let i=0;i<9;i++){let [u,v]=m[i],bit=(b>>i)&1;join(E[u][0],E[v][bit]);join(E[u][1],E[v][bit^1])}
  for(let i=0;i<18;i++){let r=find(i);weight[r]+=W[i];if(leaves.has(i))cnt[r]++;if(i===0||i===2||i===4)tm[r]++}
  let exceptional=0,tOK=false;
  for(let i=0;i<18;i++)if(par[i]===i){let n=cnt[i];if(n===2&&weight[i]!==0||n===3&&weight[i]!==6)return 0;
   if(n!==0&&n!==2){if(n!==1&&n!==3||++exceptional>1)return 0}
   if(n===3&&tm[i]===3)tOK=true}
  return exceptional===1?(tOK?2:1):0
 }
 let visited=0,unsigned=0,signed=0,weak=0,strong=0;const found=new Set,kinds={};
 const seen=new Uint8Array(512),partner=new Uint8Array(18),index=new Uint8Array(18),q=new Uint8Array(18);
 function process(m,stab){
  visited++;
  m.forEach(([u,v],i)=>{partner[u]=v;partner[v]=u;index[u]=index[v]=i});
  const fixes=[];
  for(const z of stab){
   for(let u=0;u<18;u++)q[z.p[u]]=z.p[partner[u]];
   let cmp=0;for(let u=0;u<18;u++)if(q[u]!==partner[u]){cmp=q[u]-partner[u];break}
   if(cmp<0)return;if(!cmp)fixes.push(z)
  }
  if(!viable(m))return;unsigned++;seen.fill(0);
  const trans=fixes.map(z=>{let dst=[],f=0;for(let i=0;i<9;i++){let [u,v]=m[i],j=index[z.p[u]];dst.push(j);f|=(z.flip[u]^z.flip[v])<<j}return {dst,f}});
  for(let b=0;b<512;b++)if(!seen[b]){
   signed++;for(const {dst,f} of trans){let n=f;for(let i=0;i<9;i++)n^=((b>>i)&1)<<dst[i];seen[n]=1}
   const v=leaf(m,b);if(!v)continue;weak++;if(v===2)strong++;
   let k=canonical(m,b);ck(!found.has(k),"duplicate survivor orbit");found.add(k);ck(expected.has(k),"unexpected survivor "+k);
   const kind=expected.get(k);kinds[kind]=(kinds[kind]||0)+1
  }
 }
 function complete(left,m,stab){if(!left.length){process(m,stab);return}let u=left[0];for(let j=1;j<left.length;j++){m.push([u,left[j]]);complete(left.filter((_,i)=>i!==0&&i!==j),m,stab);m.pop()}}
 for(const {m,stab} of reps){const used=new Set(m.flat());complete(all.filter(i=>!used.has(i)),m.slice(),stab)}
 ck(found.size===expected.size&&[...expected.keys()].every(k=>found.has(k)),"missing survivor orbit");
 return {scope:"Independent partial groups and complete signed orbit census under finite-model premises; geometry-to-model and terminal field gauges separate",partialGroups:groups.tested,passingGroups:groups.passing.length,fullMatchings:groups.mass,groupOrbits:reps.length,unsignedVisited:visited,unsignedOrbits:unsigned,signedOrbits:signed,weakSurvivors:weak,strongSurvivors:strong,kinds,archiveOrbits:expected.size,exactKeySetEquality:true,canonicalKeys:[...found].sort()}
}
if(typeof module!=="undefined")module.exports=Object.assign(audit,{viable,E,all,ck});
if(typeof require!=="undefined"&&require.main===module){const fs=require("fs");console.log(JSON.stringify(audit(...process.argv.slice(2).map(p=>JSON.parse(fs.readFileSync(p,"utf8")))),null,2))}
