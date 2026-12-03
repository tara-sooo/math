#!/usr/bin/env node
// D round 9: exact finite combinatorial regressions, NOT a geometry generator.
// Run node D-round-09-check.js. All coordinates in center test are scaled by 4.
'use strict';
const assert = require('node:assert/strict');
const add = (x,y) => [x[0]+y[0],x[1]+y[1]];
const sub = (x,y) => [x[0]-y[0],x[1]-y[1]];
const mul = (x,y) => [x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]];
const eq = (x,y) => x[0]===y[0] && x[1]===y[1];
const div = (x,y) => {
  const z=mul(x,[y[0],-y[1]]), d=y[0]**2+y[1]**2;
  assert(d>0 && z.every(v=>v%d===0));
  return z.map(v=>v/d);
};
const roots=[[1,0],[0,1],[-1,0],[0,-1]];
const u=roots.map(r=>r.map(v=>2*v));
const centers=new Map();
for(const a of u) for(const b of u) if(!eq(a,b))
  for(const r of roots.slice(1)) {
    const x=div(sub(b,mul(r,a)),sub(r,[1,0]));
    centers.set(x.join(','),x);
  }
const stats={};
for(const x of centers.values()) {
  const points=u.map(v=>add(x,v));
  const unseen=new Set([0,1,2,3]); const sizes=[];
  while(unseen.size) {
    const j=unseen.values().next().value;
    const group=points.map((v,k)=>roots.some(r=>eq(mul(r,points[j]),v))?k:-1).filter(k=>k>=0);
    for(const k of group) unseen.delete(k);
    sizes.push(group.length);
  }
  const key=sizes.sort((a,b)=>a-b).join('+');
  stats[key]=(stats[key]||0)+1;
}
assert.equal(centers.size,13);
assert.equal(stats['1+1+2'],12);
assert.equal(stats['4'],1);
assert.equal(Object.keys(stats).length,2);
console.log('octagon center classes (scaled by 4):', [...centers.keys()].sort().join(' '));
console.log('center orbit multiplicities:', JSON.stringify(stats));

function mesh(faces) {
  const edges=[], map=new Map(), masks=[], vertices=new Set(faces.flat());
  for(let j=0;j<faces.length;j++) {
    let mask=0;
    for(let k=0;k<faces[j].length;k++) {
      const [a,b]=[faces[j][k],faces[j][(k+1)%faces[j].length]].sort((a,b)=>a-b);
      assert.notEqual(a,b); const key=a+':'+b;
      if(!map.has(key)){map.set(key,edges.length);edges.push({a,b,faces:[]});}
      const e=map.get(key);edges[e].faces.push(j); mask ^= 1<<e;
    }
    masks.push(mask);
  }
  assert(edges.length<20 && [...vertices].every(v=>v<20));
  assert(edges.every(e=>e.faces.length===1||e.faces.length===2));
  return {faces,edges,masks,vertices:[...vertices]};
}
function even(M,x){
  let p=0;
  M.edges.forEach((e,j)=>{if(x&(1<<j))p^=(1<<e.a)^(1<<e.b);});
  return p===0;
}
function boundary(M,bits){
  let r=0; M.masks.forEach((x,j)=>{if(bits&(1<<j))r^=x;});return r;
}
function verify(M){
  const image=new Set();
  for(let x=0;x<(1<<M.faces.length);x++){
    const b=boundary(M,x);assert(even(M,b));assert(!image.has(b));image.add(b);
  }
  for(let x=0;x<(1<<M.edges.length);x++)assert.equal(even(M,x),image.has(x));
  assert.equal(M.edges.length+1,M.vertices.length+M.faces.length);
}
const stages=[
 [[0,1,2,3]],
 [[0,4,1,2,3]],
 [[0,4,1,2,5,3]],
 [[0,4,5,3],[4,1,2,5]],
 [[0,4,6,5,3],[4,1,2,5,6]],
 [[0,4,6],[0,6,5,3],[4,1,2,5,6]]
];
stages.forEach(f=>verify(mesh(f)));
console.log('direct refinement mask equivalences:',stages.length);

const G=mesh([[0,1,4,3],[1,2,5,4],[3,4,7,6],[4,5,8,7]]);
verify(G);
const C=G.faces.length, ext=C;
function reaches(nodes,adj){
  if(!nodes.length)return false;
  const allowed=new Set(nodes), seen=new Set([nodes[0]]), todo=[nodes[0]];
  for(let j=0;j<todo.length;j++) for(const [a,b] of adj){
    const v=a===todo[j]?b:b===todo[j]?a:-1;
    if(allowed.has(v)&&!seen.has(v)){seen.add(v);todo.push(v);}
  }
  return seen.size===allowed.size;
}
const dual=G.edges.map(e=>[e.faces[0],e.faces[1]??ext]);
let valid=0, invalid=0;
for(let j=0;j<3**C;j++){
  let z=j;const labels=[];
  for(let k=0;k<C;k++){labels.push(z%3);z=Math.floor(z/3);}
  labels.push(-1);const owners=[...new Set(labels.slice(0,C))];
  const good=owners.every(i=>reaches(labels.flatMap((x,f)=>x===i?[f]:[]),dual)
      &&reaches(labels.flatMap((x,f)=>x!==i?[f]:[]),dual));
  if(!good){invalid++;continue;}
  valid++;
  let cut=0; const edges=[];
  dual.forEach(([a,b],e)=>{if(labels[a]!==labels[b]){cut|=1<<e;edges.push(e);}});
  for(const i of owners){
    let bits=0; for(let f=0;f<C;f++)if(labels[f]===i)bits|=1<<f;
    const mask=boundary(G,bits);assert(mask!==0);
    for(let x=mask;x;x=(x-1)&mask)if(even(G,x))assert.equal(x,mask);
  }
  // Greedily choose a dual forest in each owner, deleting its primal edge.
  const p=Array.from({length:C},(_,i)=>i);
  const find=x=>p[x]===x?x:(p[x]=find(p[x]));
  let deleted=0, forest=0;
  for(let e=0;e<dual.length;e++){
    const [a,b]=dual[e];
    if(a===ext||b===ext||labels[a]!==labels[b]||find(a)===find(b))continue;
    // Some even mask on remaining edges contains the edge to be deleted.
    let witness=false;
    for(let x=0;x<(1<<G.edges.length);x++) if((x&(1<<e))&&!(x&deleted)&&even(G,x)){witness=true;break;}
    assert(witness);
    p[find(a)]=find(b);deleted|=1<<e;forest++;
  }
  assert.equal(forest,C-owners.length);
  // After merges all surviving noncut edges are absent from every even mask.
  for(let x=0;x<(1<<G.edges.length);x++)if(!(x&deleted)&&even(G,x))assert.equal(x&~cut,0);
  const verts=[...new Set(edges.flatMap(e=>[G.edges[e].a,G.edges[e].b]))];
  assert(reaches(verts,edges.map(e=>[G.edges[e].a,G.edges[e].b])));
  assert.equal(edges.length+1,verts.length+owners.length);
}
assert.equal(valid+invalid,81);
console.log('2x2 owner labelings: valid',valid,'rejected by dual connectivity',invalid);
console.log('all finite checks passed');
