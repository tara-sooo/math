// Exact small combinatorial regression for D round 10 (not physical enumeration).
// Run: node D-round-10-check.js
'use strict';
const assert = require('node:assert/strict');
// Centered source colors, counterclockwise; diagonals are even-indexed.
const P=['N','E','W','N','S','W','E','S'];
const D=[0,2,4,6].map(j=>[P[j],P[(j+1)%8]]);
const key=p=>p.slice().sort().join('');
assert.equal(new Set(D.map(key)).size,4);
const U=[1,3,5,7].map(j=>key([P[j],P[(j+1)%8]]));
assert.deepEqual(U.slice().sort(),['EW','EW','NS','NS']);
let checked=0;
for(const eps of [1,-1]){
 const S=eps===1?['S','E','N','W']:['N','W','S','E'];
 const sides=S.map((x,j)=>[x,S[(j+1)%4]]);
 const root=D.map((p,j)=>{
  const common=p.filter(x=>sides[j].includes(x));
  assert.equal(common.length,1);
  assert.equal(common[0],p[eps===1?1:0]);
  return p.find(x=>x!==common[0]);
 });
 for(const missing of [[0],[1],[2],[3],[0,2],[1,3]]){
  const rooted=[0,1,2,3].filter(j=>!missing.includes(j));
  const longs=missing.map(j=>sides[j]);
  // Every missing root color is a flat; a unit short shares exactly
  // one long endpoint and has the other endpoint at its flat.
  const choices=missing.map(j=>{
   const p=D[j], f=root[j];
   assert(p.includes(f));
   const v=p.find(x=>x!==f);
   return missing.filter(k=>sides[k].includes(v));
  });
  assert(choices.every((c,j)=>c.length===1&&c[0]===missing[j]));
  const remaining=[0,1,2,3].map(j=>[root[j],sides[j].find(x=>!D[j].includes(x))]);
  const groups=new Map();remaining.forEach((p,j)=>{const k=key(p);if(!groups.has(k))groups.set(k,[]);groups.get(k).push(j);});
  assert.equal(groups.size,2);
  for(const g of groups.values())assert.equal((g[1]-g[0]+4)%4,2);
  // The endpoints of any axis-parallel full-length interior cut of S
  // would have to be two existing roots on opposite sides, with the
  // two colors of its full-square-side mate.
  for(const long of longs)for(const j of rooted){
   const k=(j+2)%4;if(rooted.includes(k))assert.notEqual(key(long),key([root[j],root[k]]));
  }
  // A pair of source-to-source traces at a split corner would start
  // on distinct true-corner edges but have the same other P endpoint.
  // This check does not enumerate tree paths; that contradiction is paper.
  console.log(JSON.stringify({eps,whole:missing,roots:rooted.map(j=>[j,root[j]]),flatColors:missing.map(j=>root[j]),longerPairs:[...groups.values()]}));
  checked++;
 }
}
assert.equal(checked,12);
// All positive overlap-connected interval partitions with two unequal
// internal breakpoints and no common internal breakpoint. Scale arbitrary;
// rank positions 0,1,2,3 suffice for the order type, not metric lengths.
const shapes=new Set();
for(let bits=0;bits<4;bits++){
 const left=[0],right=[0];
 for(let j=1;j<=2;j++)((bits>>(j-1))&1?left:right).push(j);
 left.push(3);right.push(3);
 const a=left.length-1,b=right.length-1;
 shapes.add([a,b].sort((x,y)=>x-y).join('+'));
 const A=left.slice(1).map((x,i)=>[left[i],x]);
 const B=right.slice(1).map((x,i)=>[right[i],x]);
 let overlaps=0;for(const x of A)for(const y of B)if(Math.max(x[0],y[0])<Math.min(x[1],y[1]))overlaps++;
 assert.equal(overlaps,3);
}
assert.deepEqual([...shapes].sort(),['1+3','2+2']);
console.log('generic center cases:',checked,'two-flat connected order types:',[...shapes].sort().join(', '));
console.log('all finite checks passed');
// Universal alternating source matching and square-slot color test.
// This is a necessary relaxation: no owner, angles, or metric positions.
const pairings=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]];
function perms(a){return a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[x,...p])):[[]];}
const counts={};let cases=0,accepted=0;
for(const parity of [0,1]){
 const J=[0,1,2,3].map(j=>2*j+parity);
 const K=[0,1,2,3].map(j=>2*j+1-parity);
 for(let p=0;p<3;p++)for(let bits=0;bits<4;bits++){
  const pairs=[];
  pairings[p].forEach(([i,j],l)=>{
   const a=J[i],b=J[j],rev=(bits>>l)&1;
   pairs.push([a,(b+rev)%8],[(a+1)%8,(b+1-rev)%8]);
  });
  pairs.sort((a,b)=>Math.min(...a)-Math.min(...b));
  const color=Array(8);pairs.forEach((pair,j)=>pair.forEach(v=>{assert.equal(color[v],undefined);color[v]=j;}));
  assert(color.every(x=>x!==undefined));
  const Pkeys=K.map(j=>key([color[j],color[(j+1)%8]])).sort();
  let n=0;
  for(const s of perms([1,2,3]).map(a=>[0,...a]))for(const start of [0,1])for(const match of pairings){
   cases++;
   const unselected=s.map((_,i)=>s[(i+1-start)%4]);
   const selected=s.map((_,i)=>s[(i+start)%4]);
   const centers=Array(4);
   for(const [i,j] of match){centers[i]=unselected[j];centers[j]=unselected[i];}
   assert.equal(new Set(centers).size,4);
   const keys=centers.map((c,i)=>key([c,selected[i]])).sort();
   if(JSON.stringify(keys)!==JSON.stringify(Pkeys))continue;
   accepted++;n++;
  }
  const k=`pairing=${p}, reversed=${bits}`;
  counts[k]=(counts[k]||0)+n;
 }
}
assert.equal(cases,864);
console.log('alternating color tests:',cases,'accepted:',accepted,JSON.stringify(counts));
