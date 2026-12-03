// B11: reproducible complete census, exact cut certificates, integral count witnesses.
function countWitness(cols,q,d){
 const assert=(x,m)=>{if(!x)throw Error(m)},N=cols.length,R=1+Math.max(...cols.flatMap(c=>c.map(x=>x[0])));
 const A=Array.from({length:R},()=>Array(N).fill(0));cols.forEach((c,e)=>c.forEach(([i,s])=>A[i][e]+=s));
 const sum=x=>A.map(r=>r.reduce((a,b,j)=>a+b*x[j],0));
 const graph=Array.from({length:2*R},()=>[]),arcs=[];
 const ix=(i,s)=>2*i+(s===1?0:1);
 cols.forEach(([[i,s],[j,t]],e)=>{
  for(const [u,v] of [[ix(i,-s),ix(j,t)],[ix(j,-t),ix(i,s)]]){
   const id=arcs.length;arcs.push([u,v,e]);graph[u].push([v,id])
  }
 });
 const flow=Array(arcs.length).fill(0);
 for(let e=0;e<arcs.length;e++){
  const [u,v]=arcs[e];flow[e]++;
  const par=new Map([[v,null]]),stack=[v];while(stack.length&&!par.has(u)){const x=stack.pop();for(const [y,h] of graph[x])if(!par.has(y)){par.set(y,[x,h]);stack.push(y)}}
  assert(par.has(u),"no positive flow");
  let x=u;while(x!==v){const [p,h]=par.get(x);flow[h]++;x=p}
 }
 const pos=cols.map((_,i)=>flow[2*i]+flow[2*i+1]);
 assert(pos.every(x=>x>0)&&sum(pos).every(x=>x===0),"positive witness");
 const adj=Array.from({length:R},()=>[]);
 cols.forEach(([[i,s],[j,t]],e)=>{adj[i].push([j,-s*t,e,s,t]);adj[j].push([i,-s*t,e,t,s])});
 function lift(p){
  let b=sum(p).map(x=>-x/2);assert(b.every(Number.isInteger),"parity");
  const sw=Array(R).fill(0),y=Array(N).fill(0);
  for(let i=0;i<R;i++)if(!sw[i]){
   sw[i]=1;const stack=[i],C=[i],par=new Map(),tree=new Set();
   while(stack.length){const u=stack.pop();for(const [v,d,e,s,t] of adj[u])if(!sw[v]){sw[v]=d*sw[u];C.push(v);stack.push(v);par.set(v,[u,e,t,s]);tree.add(e)}}
   const B=C.reduce((x,j)=>x+sw[j]*b[j],0);
   if(B){
    const e=cols.findIndex(([[u,s],[v,t]],e)=>!tree.has(e)&&C.includes(u)&&sw[u]*s===sw[v]*t);
    assert(e>=0&&B%2===0,"lattice");
    y[e]=B/(2*sw[cols[e][0][0]]*cols[e][0][1]);
    for(const [j,s] of cols[e])b[j]-=s*y[e]
   }
   for(const v of C.slice(1).reverse()){
    const [u,e,t,s]=par.get(v);y[e]=b[v]/t;b[u]-=s*y[e];b[v]=0
   }
   assert(b[i]===0,"root")
  }
  let x=p.map((v,i)=>v+2*y[i]);assert(sum(x).every(x=>x===0),"lift");
  let k=0;for(let i=0;i<N;i++)while(x[i]+2*k*pos[i]<0)k++;
  x=x.map((v,i)=>v+2*k*pos[i]);assert(sum(x).every(x=>x===0)&&x.every((v,i)=>v>=0&&v%2===p[i]),"lift positive");
  return x
 }
 const reflection=lift(d),preserving=lift(q.map((x,i)=>x^d[i])).map((x,i)=>x+2*pos[i]),length=reflection.map((x,i)=>x+preserving[i]);
 assert(length.every((x,i)=>x>0&&x%2===q[i])&&sum(length).every(x=>x===0)&&sum(reflection).every(x=>x===0),"witness counts");
 return {length,reflection,preserving}
}
function execute(run,analyze,jointMetric,sync,parity,syncGeometry,F,emit=()=>{},allCerts=false){
 const assert=(x,m)=>{if(!x)throw Error(m)},data=[],logs=[];
 run(x=>logs.push(x),true,x=>data.push(x));
 assert(data.length===(F===1?120:480),"baseline mismatch");
 function* prod(xs,i=0,p=[]){if(i===xs.length){yield p;return}for(const x of xs[i])yield* prod(xs,i+1,[...p,x])}
 function verifyCut(s){
  const R=s.R.length,ix=(i,t)=>2*i+(t===1?0:1),C=new Set(s.cut),arcs=s.cols.flatMap(([[i,u],[j,v]])=>[[ix(i,-u),ix(j,v)],[ix(j,-v),ix(i,u)]]);
  assert(s.cut.every(x=>x>=0&&x<2*R),"cut bounds");
  assert(!C.has(s.arc[0])&&C.has(s.arc[1])&&arcs.some(a=>a.join()===s.arc.join()),"incoming edge");
  assert(arcs.every(([u,v])=>!C.has(u)||C.has(v)),"outgoing cut")
 }
 const totals={baseline:data.length,A46:0,D59:0,A49:0,motion:0,joint:0,sync:0,parity:0,geometry:0},checks={jointCertificates:0,syncPass:0,parityPass:0,geometryPass:0},profiles={},motions={},why={},residual=[],rows=[];
 const idFor=i=>`F${F}-${String(i+1).padStart(3,"0")}`;
 for(let i=0;i<data.length;i++){
  const r=data[i],id=idFor(i),a=analyze(r,F),key=JSON.stringify(r.rec),p=profiles[key]??={baseline:0,A46:0,D59:0,A49:0,motion:0,joint:0,sync:0,parity:0,geometry:0};
  p.baseline++;
  const row={id,record:r,analysis:a,stage:"baseline",counts:{joint:0,sync:0,parity:0,geometry:0},rejects:[]};
  let ok=true;
  for(const k of ["A46","D59","A49","motion"]){ok&&=!!a.stages[k];if(ok){row.stage=k;totals[k]++;p[k]++}else break}
  if(!ok){rows.push(row);continue}
  for(const [k,v] of Object.entries(a.motions))if(v.length)motions[k]=(motions[k]||0)+1;
  const j=jointMetric(r,F,a);if(!j.pass){rows.push(row);continue}
  row.stage="joint";totals.joint++;p.joint++;
  const certMap=new Map();
  for(const fr of j.frames.filter(f=>f.mask!=="0"))for(const cert of prod(fr.certs)){
   const m=cert.reduce((x,c)=>x&BigInt(c.mask),BigInt(fr.mask));if(!m)continue;
   const k=JSON.stringify(cert.map(c=>[c.nodes,c.edges,c.marks,c.vertexCert,c.path.transport]));
   if(!certMap.has(k))certMap.set(k,{cert,frames:[]});
   certMap.get(k).frames.push({sign:fr.sign,k:fr.k,axis:fr.axis,mask:m.toString()})
  }
  for(const {cert,frames} of certMap.values()){
   row.counts.joint++;checks.jointCertificates++;
   const s=sync(r,cert,null,null,F);
   if(!s.pass){
    why[s.reason]=(why[s.reason]||0)+1;
    if(s.reason==="positive-count")verifyCut(s);
    row.rejects.push({reason:s.reason,cols:s.cols,cut:s.cut,arc:s.arc,paths:s.R,nodes:cert.map(c=>c.nodes),edges:cert.map(c=>c.edges)});
    continue
   }
   row.counts.sync++;checks.syncPass++;
   const t=parity(r,F,cert,s);if(!t.pass){why[t.which+":"+t.reason]=(why[t.which+":"+t.reason]||0)+1;continue}
   row.counts.parity++;checks.parityPass++;
   const g=syncGeometry(r,F,a,cert,s);if(!g.pass){why[g.reason]=(why[g.reason]||0)+1;continue}
   row.counts.geometry++;checks.geometryPass++;
   const count=countWitness(s.cols,t.q,t.d);
   const frame=frames[0],m=BigInt(frame.mask),ownerIndex=j.choices.findIndex((_,k)=>(m>>BigInt(k))&1n);
   assert(ownerIndex>=0,"owner witness");
   const w={cert,frames,ownerIndex,ownerLabels:j.choices[ownerIndex],cols:s.cols,paths:s.R,count,geometry:g};
   if(!row.witness)row.witness=w;
   if(allCerts)emit({id,record:r,analysis:a,choices:j.choices,witness:w})
  }
  for(const k of ["sync","parity","geometry"])if(row.counts[k]){row.stage=k;totals[k]++;p[k]++}
  if(row.stage==="geometry"){residual.push(id);row.rejects=[]}
  rows.push(row)
 }
 assert(totals.A46===(F===1?72:288)&&totals.motion===(F===1?72:96)&&totals.sync===(F===1?48:64)&&totals.geometry===totals.sync,"round11 regression");
 return {summary:{F,totals,checks,profiles,motions,why,residual,baselineLog:logs.at(-1)},rows}
}
module.exports={execute,countWitness};
if(typeof require!=="undefined"&&require.main===module){
 const {analyze}=require("./analyze"),{jointMetric}=require("./joint-metric"),{sync}=require("./sync"),{parity}=require("./parity"),{syncGeometry}=require("./sync-geometry");
 for(const F of [1,2]){
  const {run}=require("../round-10/"+(F===1?"one-flat-local.js":"two-flat-local.js"));
  const z=execute(run,analyze,jointMetric,sync,parity,syncGeometry,F,x=>console.log(JSON.stringify({certificate:x})),process.argv.includes("--all-certs"));
  if(process.argv.includes("--records"))for(const row of z.rows)console.log(JSON.stringify(row));
  console.log(JSON.stringify({summary:z.summary}));
 }
}
