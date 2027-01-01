#!/usr/bin/env node
"use strict";
// Exact short-core necessary conditions. Node standard library only.
// Public finite integer elimination; no actual dissection asserted.
const assert=require("node:assert/strict");
function canonicalWords(k){
 const reps=new Set,w=[];
 function visit(){
  if(w.length===k){
   if(w[0]===w[k-1])return;
   const even=[0,0,0,0],odd=[0,0,0,0];
   w.forEach((a,i)=>(i%2?odd:even)[a]++);
   if(even.some((a,i)=>a!==odd[i])||even.filter(Boolean).length<3)return;
   const norms=[];
   for(const rev of [w,w.slice().reverse()])for(let i=0;i<k;i++){
    const a=[...rev.slice(i),...rev.slice(0,i)],map=new Map;
    norms.push(a.map(x=>{if(!map.has(x))map.set(x,map.size);return map.get(x)}).join(""));
   }
   reps.add(norms.sort()[0]);return;
  }
  for(let a=0;a<4;a++){
   if(w.length&&a===w[w.length-1])continue;
   if(a>Math.max(-1,...w)+1)continue;
   w.push(a);visit();w.pop();
  }
 }
 visit();return [...reps].sort();
}
function classify(reps){
const zero=[0,0,0],add=(a,b,s=1)=>a.map((x,i)=>x+s*b[i]),sc=(a,s)=>a.map(x=>x*s),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b),norm=x=>{let g=x.reduce(gcd,0);return g?x.map(v=>v/g):x},nz=x=>x.some(v=>v!==0);
function perms(a){if(!a.length)return [[]];return a.flatMap((v,i)=>perms(a.filter((_,j)=>i!==j)).map(w=>[v,...w]))}
let out=[];
for(let wstr of reps){
 let w=wstr.split('').map(Number);
 for(let di=1;di<8;di++){
  let det=[1,...[0,1,2].map(i=>di>>i&1?-1:1)],q=[0,0,0],ss=[];
  for(let t=0;t<w.length;t++){let i=w[t],ki=zero.map((_,j)=>i===j+1?1:0);if(t%2===0){ss.push(q);q=add(sc(q,det[i]),ki)}else{q=sc(add(q,ki,-1),det[i]);ss.push(q)}}
  let match=[[]];
  for(let i=0;i<4;i++){let E=w.flatMap((x,t)=>x===i&&t%2===0?[t]:[]),O=w.flatMap((x,t)=>x===i&&t%2===1?[t]:[]);let Os=perms(O);match=match.flatMap(M=>Os.map(o=>M.concat(E.map((e,j)=>[e,o[j]]))))}
  const memo={};
  for(let M of match){
   let rows=M.map(([i,j])=>add(ss[i],ss[j],-1)).filter(nz);if(nz(q))rows.push(q);
   let r=rows.length?1:0,nv=null;for(let a of rows)for(let b of rows){let c=cross(a,b);if(nz(c)){r=2;nv=norm(c)}}
   if(r===2&&rows.some(a=>dot(a,nv)!==0))r=3;if(r===3)continue;
   let ks=[];
   if(r===2){let comb=[0,...nv],shift=[],ref=[];for(let i=0;i<4;i++)(det[i]===1?shift:ref).push(comb[i]);for(let a of ref)for(let b of ref)shift.push(a-b);if(shift.reduce(gcd,0)!==1)continue;ks=[nv,sc(nv,-1)]}else for(let n=0;n<8;n++){let k=[n&1,n>>1&1,n>>2&1];if(rows.every(a=>dot(a,k)%2===0)&&nz(k))ks.push(k)}
   let results={4:new Set,8:new Set};
   for(let k of ks){
    let qp=k.map((v,i)=>((v+(det[i+1]===-1?1:0))%2+2)%2);
    const key=qp.join('');if(memo[key]){for(let e of [4,8])for(let a of memo[key][e])results[e].add(a);continue}
    let local={4:new Set,8:new Set};
    for(let e of [4,8])for(let code=0;code<e**3;code++){
      let tt=[0,code%e,Math.floor(code/e)%e,Math.floor(code/e**2)%e],bs=[0,1,2].map(i=>((di>>i&1)<<0)|((tt[i+1]%2)<<1)|((qp[i]&1)<<2));
      let seen=new Set([0]);for(let b of bs)for(let s of [...seen])seen.add(s^b);if(seen.size!==8)continue;
      let rr=0,dd=1;for(let j=0;j<w.length;j++){let i=w[j],a=det[i],b=tt[i];if(j%2)b=-a*b;rr=a*rr+b;dd*=a}
      let u=((rr%e)+e)%e;if(dd===1&&u){results[e].add(u);local[e].add(u)}
    }
    memo[key]=local;
   }
   if(results[4].size||results[8].size)out.push({w:wstr,det:di,r,nv,rows,M,ks,w4:[...results[4]].sort(),w8:[...results[8]].sort()})
  }
 }
}
return out;
}
const expected={10:[3,3,20,2,3],12:[13,8,166,3,4],14:[56,35,692,5,6]};
for(const k of [10,12,14]){
 const words=canonicalWords(k),a=classify(words);
 assert(a.every(x=>x.r===2));
 const maxK=Math.max(...a.flatMap(x=>x.nv.map(Math.abs)));
 const maxQ=Math.max(...a.flatMap(x=>x.ks.flatMap(ks=>ks.map((v,i)=>Math.abs(v+((x.det>>i)&1))))));
 const result=[words.length,new Set(a.map(x=>x.w)).size,a.length,maxK,maxQ];
 assert.deepEqual(result,expected[k]);
 console.log(k,": total words, surviving words, necessary branches, max abs edge shift, max abs vertex shift =",result.join(" "));
 if(process.argv.includes("--branches")){
  for(const x of a)console.log(JSON.stringify(x));
 }
}
