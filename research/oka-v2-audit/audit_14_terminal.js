// Round 4: independent enumeration of the three 14-terminal charts.
// No author code loaded. JSON inputs used only to compare resulting keys.
// All exact rational computations with bounded integer row elimination.
"use strict";
const fs=require("fs");
const ck=(v,m)=>{if(!v)throw Error(m)};
const E=[[0,1],[1,2],[2,3],[3,4],[4,5],[5,0],[6,7],[7,8],[8,9],[9,10],[10,6],[12,11],[11,13],[12,13]];
const row=[0,0,1,1,2,2,3,3,4,5,6,7,7,7];
const g=(a,b)=>b?g(b,a%b):Math.abs(a);
const norm=a=>{let d=a.reduce(g,0)||1;return a.map(x=>x/d)};
const sg=(p,q)=>{if(!p||!q||p*q>0)return Math.sign(p||q);let d=BigInt(p)**4n-3n*BigInt(q)**4n;return Math.sign(p)*(d>0n?1:d<0n?-1:0)};
const cache=new Map;
function metric(m){
 const cols=m.map(([a,b])=>[2*row[a]+ +(a===13),2*row[b]+ +(b===13)].sort((u,v)=>u-v)).sort((u,v)=>u[0]-v[0]||u[1]-v[1]);
 const key=JSON.stringify(cols);if(cache.has(key))return cache.get(key);
 const A=Array.from({length:8},(_,i)=>cols.map(c=>c.reduce((s,x)=>s+(x>>1===i?1-2*(x&1):0),0)).concat(i<3?2:0,i>=3&&i<7?1:0));
 let r=0,piv=[];
 for(let j=0;j<7;j++){
  let i=A.findIndex((a,i)=>i>=r&&a[j]);if(i<0)continue;
  [A[i],A[r]]=[A[r],A[i]];
  for(let i=0;i<8;i++)if(i!==r&&A[i][j]){
   let a=A[r][j],b=A[i][j];A[i]=norm(A[i].map((x,k)=>a*x-b*A[r][k]));ck(A[i].every(Number.isSafeInteger),"integer bound");
  }
  piv.push(j);r++;
 }
 let value=2;
 if(A.slice(r).some(a=>a[7]||a[8]))value=0;
 else for(let i=0;i<r;i++){let a=A[i],j=piv[i];if(a.slice(0,7).every((x,k)=>k===j||!x)&&sg(a[7],a[8])*Math.sign(a[j])<=0)value=1}
 cache.set(key,value);return value
}
const mask=v=>v.reduce((s,x)=>s|1<<x,0),ALL=(1<<14)-1;
const key=(m,b)=>JSON.stringify([m,b]);
function phases(m,b){
 let offsets=[0,0,8,8,16,16,0,0,6,12,18];
 for(let p of [0,1]){
  let R=[];
  for(let i=0;i<7;i++){
   let [e,f]=m[i];if(e>=11||f>=11)continue;
   let u=+(e>=6),v=+(f>=6),bit=((b>>i)&1)^(p*(u^v)),h=bit^1^u^v,s=1-2*h;
   let de=p&&u?12-offsets[e]:offsets[e],df=p&&v?12-offsets[f]:offsets[f];
   R.push([-h,v-s*u,((df-s*de+12*bit)%24+24)%24])
  }
  ck(R.some(([x,y,c])=>!x&&!y&&c===12),"no halfturn");
  ck(R.some(([x,y])=>R.some(([u,v])=>Math.abs(x*v-y*u)===1)),"no minor");
 }
 ck(m.some(([a,b])=>a===13&&b<11||b===13&&a<11),"long not exterior");
}
function audit(old){
 const profiles=["D2xD5","E1xD10","D3xD10"],weights=[[4,6,4,6,4,6,-3,-6,-3,-9,-9,6,0,0],[4,6,4,6,4,12,-3,-6,-3,-9,-9,-6,0,0],[4,6,4,6,4,6,-3,-6,-3,-9,-9,-6,0,0]],def=[6,0,-6];
 let expected=[new Set(old[0].keys.map(r=>key(r.m,r.b))),new Set(old[1].records.map(r=>key(r.m,r.b))),new Set([...old[2].forestKeys.map(r=>key(...r)),...old[2].cycle.map(r=>key(r.m,r.b))])];
 const stats=profiles.map(profile=>({profile,matchings:0,consistent:0,fixedPositive:0,retained:0,forest:0,phase:0,splitInW:0})),found=profiles.map(()=>new Set);
 let m=[];
 const par=new Uint8Array(14),bits=new Int32Array(14);
 const root=i=>{while(par[i]!==i){par[i]=par[par[i]];i=par[i]}return i};
 const T=mask([0,2,4]),S=mask([6,8]),split=mask([9,10]);
 function test(){
  let v=metric(m);
  for(let i=0;i<3;i++){stats[i].matchings++;if(v)stats[i].consistent++;if(v===2)stats[i].fixedPositive++}
  if(!v)return;
  for(let b=0;b<128;b++){
   for(let i=0;i<14;i++){par[i]=i;bits[i]=0}
   for(let i=0;i<7;i++){let [e,f]=m[i],s=(b>>i)&1;par[root(E[e][0])]=root(E[f][s]);par[root(E[e][1])]=root(E[f][s^1])}
   for(let i=0;i<14;i++)bits[root(i)]|=1<<i;
   let Y=bits[root(0)],W=bits[root(6)];
   if((Y&T)!==T||(Y&S)||(W&S)!==S||(Y&split)!==0&&(Y&split)!==split||(W&split)!==0&&(W&split)!==split)continue;
   for(let i=0;i<3;i++){
    if(i&&v!==2)continue;if(i===1&&!(Y&1<<5))continue;
    let sum=c=>weights[i].reduce((s,w,j)=>s+((c>>j&1)?w:0),0);
    if(sum(Y)!==def[i]||sum(W)!==0)continue;
    if(i&&((Y&split)!==split))throw Error("split deduction");
    let k=key(m,b);ck(!found[i].has(k),"duplicate");found[i].add(k);stats[i].retained++;
    if(W&split)stats[i].splitInW++;
    if((Y|W)===ALL)stats[i].forest++;
    else{ck(i===2,"nonforest");phases(m,b);stats[i].phase++}
   }
  }
 }
 function rec(rem){if(!rem){test();return}let a=31-Math.clz32(rem&-rem);rem^=1<<a;for(let w=rem;w;w&=w-1){let b=31-Math.clz32(w&-w);m.push([a,b]);rec(rem^(1<<b));m.pop()}}
 rec(ALL);
 for(let i=0;i<3;i++){ck(found[i].size===expected[i].size&&[...found[i]].every(k=>expected[i].has(k)),profiles[i]+" key mismatch");stats[i].exact=true;stats[i].keys=[...found[i]].sort()}
 return {scope:"Complete finite relaxed 14-terminal census and all forest/phase checks, physical entrance separate",stats}
}
if(require.main===module)console.log(JSON.stringify(audit(process.argv.slice(2).map(p=>JSON.parse(fs.readFileSync(p,"utf8"))))));
