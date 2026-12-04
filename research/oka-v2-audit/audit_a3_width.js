// Independent matching/contour enumeration and affine width checks for D1xA3.
// All mode0 and mode1 post-area keys compared against the published B1018 list.
"use strict";
const {viable,E,all,ck}=require("./audit_a5_coverage.js");
const row=[0,0,1,1,2,2,3,3,4,5,5,6,7,7,7,8,8,8];
const sign=e=>e===14||e===17?-1:1;
const mask=xs=>xs.reduce((m,i)=>m|1<<i,0),ALL=(1<<18)-1;
const tc=[0,2,4],sc=[6,8,9,11],tr=[1,3,5],sr=[7,10,12,15];
const TM=mask(tc),SM=mask(sc),TR=mask(tr),SR=mask(sr);
const pop=n=>{let c=0;for(;n;n&=n-1)c++;return c};
function algSign(P){
 let p=P.map(BigInt);if(p.every(x=>!x))return 0;
 // Dyadic rational brackets, with directed extrema for each monomial.
 let l=1n,u=2n,d=1n,n=BigInt(p.length-1);
 while(true){
  let lo=0n,hi=0n;
  for(let i=0;i<p.length;i++){let j=BigInt(i),q=p[i]*d**(n-j);lo+=q*(q>=0?l:u)**j;hi+=q*(q>=0?u:l)**j}
  if(lo>0n)return 1;if(hi<0n)return -1;
  let mid=l+u;d*=2n;l*=2n;u*=2n;
  if(mid**4n<3n*d**4n)l=mid;else u=mid;
 }
}
function rref(m){
 let a=Array.from({length:9},(_,i)=>m.map(p=>BigInt(p.filter(e=>row[e]===i).reduce((s,e)=>s+sign(e),0))).concat([BigInt(i<3?2:0),BigInt(i>=3&&i<7?1:0)]));
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const normalize=r=>{let d=r.reduce(gcd,0n)||1n;return r.map(x=>x/d)};
 let k=0,piv=[];
 for(let j=0;j<9;j++){
  let i=a.findIndex((r,i)=>i>=k&&r[j]!==0n);if(i<0)continue;
  [a[k],a[i]]=[a[i],a[k]];
  for(let i=0;i<9;i++)if(i!==k&&a[i][j])a[i]=normalize(a[i].map((v,h)=>a[k][j]*v-a[i][j]*a[k][h]));
  piv.push(j);k++;
 }
 ck(a.slice(k).every(r=>r.every(x=>!x)),"consistency");
 let f=all.slice(0,9).filter(i=>!piv.includes(i)),ex=[];
 for(const i of f){let v=f.map(j=>BigInt(i===j));ex[i]={v,p:0n,q:0n,d:1n}}
 for(let i=0;i<k;i++){
  let j=piv[i],s=a[i][j]<0n?-1n:1n;
  ex[j]={v:f.map(h=>-s*a[i][h]),p:s*a[i][9],q:s*a[i][10],d:s*a[i][j]}
 }
 return {rank:k,L:all.map(e=>ex[m.findIndex(p=>p.includes(e))])}
}
function add(x,y,sg=1n){return {v:x.v.map((v,i)=>v*y.d+sg*y.v[i]*x.d),p:x.p*y.d+sg*y.p*x.d,q:x.q*y.d+sg*y.q*x.d,d:x.d*y.d}}
function is(x,p,q,d=1n){return x.v.every(v=>!v)&&d*x.p===p*x.d&&d*x.q===q*x.d}
function sumGeA(x,y){let z=add(x,y);ck(z.v.every(v=>!v),"sum not fixed");return algSign([z.p,z.q-z.d])>=0}
function area(x,y){return algSign([x.p*y.p-2n*x.d*y.d,x.p*y.q+x.q*y.p,x.q*y.q])<=0}
function chain(x){return algSign([x.p*x.p,2n*x.p*x.q,x.q*x.q-2n*x.d*x.d])<=0}
function audit(archive){
 const results=[];
 for(let mode=0;mode<2;mode++){
  let m=Array(9),fixed=[[8,14],[11,mode?15:17]],stats={match:0,fixedPositive:0,signed:0,areaChain:0,rank8:0,rank9:0,terminal:0},keys=[];
  fixed.forEach((p,i)=>m[i]=p);
  const par=new Uint8Array(18),parts=new Int32Array(18);
  const root=x=>{while(par[x]!==x){par[x]=par[par[x]];x=par[x]}return x};
  // No pair may immediately identify a T apex and an S apex.
  const opt=all.map(x=>all.map(y=>[0,1].filter(b=>!E[x].some((u,i)=>{let v=E[y][i^b];return (TM>>u&1)&&(SM>>v&1)||(SM>>u&1)&&(TM>>v&1)}))));
  function complete(){
   stats.match++;if(!viable(m))return;stats.fixedPositive++;
   if(m.some(([x,y])=>!opt[x][y].length))return;
   let lengths=null;
   function bits(i,b){
    if(i<9){let [x,y]=m[i];for(let bit of opt[x][y])bits(i+1,b|(bit<<i));return}
    for(let v=0;v<18;v++){par[v]=v;parts[v]=0}
    for(let j=0;j<9;j++){let [x,y]=m[j],t=(b>>j)&1;par[root(E[x][0])]=root(E[y][t]);par[root(E[x][1])]=root(E[y][1^t])}
    for(let v=0;v<18;v++)parts[root(v)]|=1<<v;
    let Y=parts[root(0)];if((Y&TM)!==TM||Y&SM||pop(Y&SR)!==pop(Y&TR)+3)return;
    let ws=[],other=0;
    for(let c of parts){if(!c||c===Y)continue;let l=pop(c&SM);if(l===2){if(pop(c&TR)!==pop(c&SR)+1)return;ws.push(c)}else if(!l)other|=c;else return}
    if(ws.length!==2||pop(other&TR)!==pop(other&SR)||mode&&!ws.some(c=>c>>15&1))return;
    stats.signed++;
    if(lengths===null)lengths=rref(m);
    let {rank,L}=lengths;
    if(rank===9&&(!tc.every(v=>area(L[v],L[(v+5)%6]))||![14,17].every(e=>chain(L[e]))))return;
    stats.areaChain++;stats["rank"+rank]++;
    if(!mode&&rank===9)ck([[7,9],[10,6]].every(([x,y])=>sumGeA(L[x],L[y])),"width rank9");
    else if(!mode&&rank===8){
      ck((Y&SR)===SR&&pop(Y&TR)===1&&ws.every(c=>pop(c&TR)===1),"rank8 color");
      for(let [x,y] of [[7,9],[10,6]]){let z=add(L[x],L[y],-1n);ck(is(z,2n,-1n)||is(z,-2n,1n),"width difference")}
    }else if(mode&&rank===9){
      let W=ws.find(c=>c>>15&1),eligible=tr.filter(v=>W>>v&1);ck(eligible.length>0,"root");
      for(let v of eligible){let x=L[v-1],y=L[v];ck(is(x,0n,1n,2n)&&is(y,4n,-1n,2n)||is(y,0n,1n,2n)&&is(x,4n,-1n,2n),"root width")}
    }else throw Error("unexpected rank");
    stats.terminal++;
    keys.push(m.map(([x,y],i)=>[x,y,(b>>i)&1].join(",")).sort().join(";"))
   }
   bits(0,0)
  }
  function rec(left,i){if(!left){complete();return}let x=31-Math.clz32(left&-left);left^=1<<x;for(let w=left;w;w&=w-1){let y=31-Math.clz32(w&-w);m[i]=[x,y];rec(left^(1<<y),i+1)}}
  rec(ALL^mask(fixed.flat()),2);
  const old=archive.result.find(r=>r.mode===mode),expected=new Set((mode?old.partial:old.keys).map(x=>x.key));
  ck(new Set(keys).size===keys.length&&keys.length===expected.size&&keys.every(k=>expected.has(k)),"archive key mismatch");
  results.push({mode,stats,exactKeySetEquality:true,keys:keys.sort()})
 }
 return {scope:"A3 complete two-mode finite enumeration and affine width predicates; physical intermediate-lane and separation implications reviewed separately",results}
}
if(typeof module!=="undefined")module.exports=audit;
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(audit(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));
