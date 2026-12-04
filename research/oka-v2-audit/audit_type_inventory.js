"use strict";
// Independent audit of report 27 v2, DOI 10.5281/zenodo.24825873,
// Tables 1–4, appendix A, and section 6.1. No upstream code imported.
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ck=(x,m)=>{if(!x)throw Error(m)};
function* multisets(n,k,min=0,p=[]){if(!k){yield p;return}for(let x=min;x<n;x++)yield* multisets(n,k-1,x,[...p,x])}
function* perms(a,p=[]){if(!a.length){yield p;return}for(let i=0;i<a.length;i++)if(i===0||a[i]!==a[i-1])yield* perms(a.filter((_,j)=>i!==j),[...p,a[i]])}
function normalize(w){let m=new Map;return w.map(x=>{if(!m.has(x))m.set(x,m.size);return m.get(x)})}
function key(N,p,d,w,inner){
 const n=p.length,m=2*N;let keys=[];
 for(let s of [1,-1])for(let rot=0;rot<m;rot+=2)for(let start=0;start<n;start++){
  let is=Array.from({length:n},(_,i)=>(start+s*i+n)%n);
  keys.push(JSON.stringify([is.map(i=>(s*p[i]+rot+m)%m),is.map(i=>d[i]),normalize(is.map(i=>w[(i+(s===1?0:n-1))%n])),inner]));
 }
 return keys.sort()[0]
}
function ownersOK(N,p,d,w){
 const n=p.length,m=2*N,sets=Array.from({length:N},()=>new Set);
 for(let i=0;i<n;i++){
  let a=p[i],b=p[(i+1)%n]+(i===n-1?m:0);
  for(let x=a;x<=b;x++)if(x%2===0)sets[(x%m)/2].add(w[i]);
  if(a%2===0&&d[i]===2)for(let j=0;j<3;j++)sets[a/2].add(j);
 }
 ck(sets.every(s=>s.size),"uncovered vertex");
 return sets.every((s,i)=>sets.every((t,j)=>i>=j||!(N===3||j-i===2)||[...s].every(x=>!t.has(x))))
}
const families=[["A",[1,1],[[0,1]],["cc","cf","ff","cr","fr","rr"]],["B",[1,2],[[0,1]],["c","f","r"]],["C",[2,2],[[0,1]],[""]],["D",[1,1,1],[[0,1,2]],["c","f","r"]],["E",[1,1,2],[[0,1,2]],[""]],["F",[1,1,1,1],[[0,1,0,2],[0,1,2,1]],[""]]];
function enumerate(N){
 const out=new Map;
 for(const [fam,d0,words,inners] of families)for(const p of multisets(2*N,d0.length)){
  if(p.some((x,i)=>x%2===0&&i&&p[i-1]===x))continue;
  for(const d of perms(d0))for(const w of words)if(ownersOK(N,p,d,w))for(const inner of inners)out.set(key(N,p,d,w,inner),{fam,p,d,w,inner});
 }
 return out
}
const T=[],S=[];
function row(dest,name,p,d,w,inner){dest.push({name,p,d,w:[...w].map(Number),inner})}
for(const [i,x] of ["c","f","r"].entries())row(T,"D"+(i+1),[1,3,5],[1,1,1],"012",x);
row(T,"E1",[1,3,5],[1,1,2],"012","");row(T,"F1",[1,1,3,5],[1,1,1,1],"0102","");
for(const [i,x] of ["cc","cf","ff","cr","fr","rr"].entries())row(S,"A"+(i+1),[1,5],[1,1],"01",x);
for(const [i,x] of ["c","f","r"].entries())row(S,"B"+(i+1),[1,5],[1,2],"01",x);
row(S,"C1",[1,5],[2,2],"01","");
for(const [i,p] of [[1,1,5],[1,3,5],[0,1,5],[0,3,5],[0,2,5]].entries())for(const [j,x] of ["c","f","r"].entries())row(S,"D"+(i+1+5*j),p,[1,1,1],"012",x);
for(const [i,[p,d]] of [[[1,1,5],[1,2,1]],[[1,3,5],[1,1,2]],[[1,1,5],[1,1,2]],[[1,3,5],[1,2,1]],[[0,3,5],[1,1,2]],[[0,1,5],[1,1,2]],[[0,1,5],[1,2,1]],[[0,2,5],[1,1,2]]].entries())row(S,"E"+(i+1),p,d,"012","");
for(const [i,[p,w]] of [[[1,1,1,5],"0102"],[[1,1,3,5],"0102"],[[1,1,5,5],"0102"],[[1,1,3,7],"0121"],[[0,1,1,5],"0121"],[[0,1,3,7],"0121"],[[0,1,5,5],"0102"],[[0,1,5,6],"0102"],[[0,3,3,5],"0121"],[[0,2,5,5],"0102"],[[1,1,3,7],"0102"]].entries())row(S,"F"+(i+1),p,[1,1,1,1],w,"");
function compare(N,table){
 const generated=enumerate(N),known=new Map(table.map(r=>[key(N,r.p,r.d,r.w,r.inner),r.name]));
 ck(known.size===table.length,"table collision");
 const missing=[...generated].filter(([k])=>!known.has(k)).map(([k,v])=>v),extra=[...known].filter(([k])=>!generated.has(k)).map(([k,v])=>v);
 ck(!missing.length&&!extra.length,"table coverage");
 return {generated:generated.size,table:table.length,missing,extra}
}
// Compute local H sets in two independent ways: exact interval cells and integer grid.
const cache=new Map;
function local(total,kinds){
 const k=total+":"+kinds;if(cache.has(k))return cache.get(k);
 const point=[[12,12,1],[24,24,-1],[48,48,1],[60,60,-1]];
 const open=[[0,12,0],[12,24,0],[24,36,0],[36,48,0],[48,60,0],[60,72,0]];
 const cells=point.concat(open);let symbolic=new Set,grid=new Set;
 function walk(i,lo,hi,h){
  if(i===kinds.length){if(lo===hi?lo===total:lo<total&&total<hi)symbolic.add(h);return}
  for(const [a,b,c] of cells)if(kinds[i]==="c"?b<=36:a>=36)walk(i+1,lo+a,hi+b,h+c)
 }
 function integer(i,left,h){
  if(i===kinds.length){if(!left)grid.add(h);return}
  let [a,b]=kinds[i]==="c"?[1,35]:[37,71];
  for(let x=a;x<=Math.min(b,left);x++)integer(i+1,left-x,h+([12,48].includes(x)?1:[24,60].includes(x)?-1:0))
 }
 walk(0,0,0,0);integer(0,total,0);ck(eq([...symbolic].sort(),[...grid].sort()),"continuous/grid discrepancy");
 const result=[kinds.split("").reduce((s,x)=>s+(x==="c"?1:-1),0),[...symbolic].sort((a,b)=>a-b)];cache.set(k,result);return result
}
function sites(N,r){
 let a=[];
 for(let v=0;v<N;v++){let i=r.p.indexOf(2*v);a.push([N===3?12:18,"c".repeat(i<0?1:r.d[i]+1)])}
 r.p.forEach((p,i)=>{if(p%2)a.push([36,"c".repeat(r.d[i]+1)])});
 for(const x of r.inner)a.push(x==="f"?[36,"cc"]:[72,x==="c"?"ccc":"ccr"]);
 return a
}
function score(N,r){let C=0,H=new Set([0]);for(const [total,kinds] of sites(N,r)){const [c,h]=local(total,kinds);C+=c;H=new Set([...H].flatMap(x=>h.map(y=>x+y)))}return {C,H:[...H].sort((a,b)=>a-b)}}
const expected={D1:"A3 A4 B1 D3 D4 D6 D7 F1 F2 F3 F4 F11",D2:"A5 B2 D5 D11 D12 E1 E2 E3 E4",D3:"A6 B3 C1 D10 D13 D14 E5 E6 E7 F8 F10",E1:"A6 B3 C1 D10 D13 D14 E5 E6 E7 F8 F10",F1:"A5 B2 D5 D11 D12 E1 E2 E3 E4"};
function* partitions(n,blocks=[],i=0){if(i===n){yield blocks;return}for(let j=0;j<blocks.length;j++)yield* partitions(n,blocks.map((b,k)=>k===j?[...b,i]:b),i+1);yield* partitions(n,[...blocks,[i]],i+1)}
function resource(t,s){
 const tokens=[{l:3,b:0,s:0,y:1}];
 for(let i=0;i<4;i++){let j=s.p.indexOf(2*i),d=j<0?1:s.d[j]+1;tokens.push({l:+(d===1),b:+(d===3),s:1,y:0})}
 for(const r of [t,s]){
  const b=r.p.reduce((sum,p,i)=>sum+ +(p%2===1&&r.d[i]===2),0)+[...r.inner].filter(x=>x!=="f").length;
  for(let i=0;i<b;i++)tokens.push({l:0,b:1,s:0,y:0})
 }
 let valid=0,rank2=0,cyclicY=0,both=0;
 for(const p of partitions(tokens.length)){
  let ok=true,r2=false,cy=false;
  for(const block of p){
   let a={l:0,b:0,s:0,y:0};for(const i of block)for(const k of Object.keys(a))a[k]+=tokens[i][k];
   let beta2=2+a.b-a.l;if(a.s%2||beta2<0||beta2%2){ok=false;break}
   r2 ||= beta2>=4;cy ||= !!a.y&&beta2>0;
  }
  if(ok){valid++;rank2+=+r2;cyclicY+=+cy;both+=+(r2&&cy)}
 }
 return {valid,rank2,cyclicY,both}
}
function audit(){
 const topology={T:compare(3,T),S:compare(4,S)},pairs=[],flat=[0,0,0],scores={T:{},S:{}},resources={};
 for(const [N,rows,k] of [[3,T,"T"],[4,S,"S"]])for(const r of rows)scores[k][r.name]=score(N,r);
 for(const t of T)for(const s of S){let x=scores.T[t.name],y=scores.S[s.name];if(x.C===y.C&&x.H.some(h=>y.H.includes(h))){let k=t.name+"x"+s.name;pairs.push(k);flat[([...t.inner,...s.inner].filter(x=>x==="f")).length]++;resources[k]=resource(t,s)}}
 let want=Object.entries(expected).flatMap(([t,ss])=>ss.split(" ").map(s=>t+"x"+s));
 ck(eq([...pairs].sort(),[...want].sort()),"pair mismatch");
 const totals=Object.fromEntries(["valid","rank2","cyclicY","both"].map(k=>[k,Object.values(resources).reduce((s,r)=>s+r[k],0)]));
 return {topology,scores,local_score_sets:Object.fromEntries(cache),pairs,flat,resources,totals,scope:"Conditional on six skeleton families and owner words; interval-cell H and integer grid checked independently; resource partitions include vertex parity and leaf-degree identity."}
}
if(typeof module!=="undefined")module.exports=audit;
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(audit(),null,2));
