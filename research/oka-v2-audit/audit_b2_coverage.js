// B2 finite coverage audit using shared independent signed-incidence test.
// All actual matchings in two canonical U modes, with simultaneous endpoint bits.
// Compare exact signed keys, then classify all terminal components independently.
"use strict";
const {viable,E,all,ck}=require("./audit_a5_coverage.js");
const mask=xs=>xs.reduce((m,i)=>m|1<<i,0);
const SM=mask([6,8,9,11]),YM=mask([0,2,4,10]),TM=mask([1,3,5,12]),SS=mask([7,15]);
const ALL=(1<<18)-1;
const pop=n=>{let c=0;for(;n;n&=n-1)c++;return c};
function audit(old0,old1){
 const expected=[new Map(old0.records.map(r=>[r.key,r.terminal])),new Map(old1.witness.map(r=>[r.id,r.term]))];
 const stats=[];
 for(let mode=0;mode<2;mode++){
  const count={raw:0,canonical:0,fixedPositive:0,signed:0,forest:0,phase:0},found=new Set;
  const m=Array(9),partner=new Uint8Array(18),par=new Uint8Array(18),component=new Int32Array(18);
  const root=i=>{while(par[i]!==i){par[i]=par[par[i]];i=par[i]}return i};
  let Wneed,forbid,opt;
  function bits(i,b){
   if(i<9){let [x,y]=m[i];for(let k of opt[x][y])bits(i+1,b|k<<i);return}
   for(let v=0;v<18;v++){par[v]=v;component[v]=0}
   for(let j=0;j<9;j++){
    let [x,y]=m[j],k=(b>>j)&1;
    par[root(E[x][0])]=root(E[y][k]);par[root(E[x][1])]=root(E[y][1^k]);
   }
   for(let v=0;v<18;v++)component[root(v)]|=1<<v;
   const Y=component[root(0)];
   if((Y&YM)!==YM||Y&SM||pop(Y&TM)!==pop(Y&SS))return;
   let nW=0,nComp=1;
   for(let v=0;v<18;v++){let c=component[v];if(!c||c===Y)continue;nComp++;
    let n=pop(c&SM);
    if(!n){if(c&Wneed)return;continue}
    if(n!==2)return;
    if(mode){if(pop(c&TM)!==1+pop(c&SS))return}
    else{if(pop(c&TM)!==1||c&SS||!(c&mask([1,12])))return}
    nW++;
   }
   if(nW!==2)return;
   let kind=nComp===3?"forest":"phase";
   let k=mode?b+" "+m.map(p=>p.join(",")).join(" "):b+":"+m.map(p=>p.join(",")).join(" ");
   ck(!found.has(k),"duplicate");found.add(k);ck(expected[mode].has(k),"extra key "+k);
   ck((expected[mode].get(k)==="forest")===(kind==="forest"),"terminal type");
   count.signed++;count[kind]++;
  }
  function complete(){
   count.raw++;
   if(!mode){
    // Short-end exchanges preserve the two signed length rows. All masks
    // are subsequently retained; no assumption about equal endpoint bits.
    for(let k=1;k<4;k++){
     let perm=x=>k&1&&(x===12||x===13)?25-x:k&2&&(x===15||x===16)?31-x:x;
     for(let i=0;i<18;i++){let p=perm(partner[perm(i)]);if(p!==partner[i]){if(p<partner[i])return;break}}
    }
   }
   count.canonical++;
   if(!viable(m))return;count.fixedPositive++;
   if(m.some(([x,y])=>!opt[x][y].length))return;
   bits(0,0)
  }
  function rec(left,i){
   if(!left){complete();return}
   let x=31-Math.clz32(left&-left);left^=1<<x;
   for(let w=left;w;w&=w-1){let y=31-Math.clz32(w&-w);m[i]=[x,y];partner[x]=y;partner[y]=x;rec(left^(1<<y),i+1)}
  }
  function run(fixed){
   Wneed=mode?SM|mask(E[fixed[0][1]])|mask(E[fixed[1][1]]):SM|mask([1,12]);
   forbid=mode?YM:YM|mask([3,5,7,15]);
   opt=all.map(x=>all.map(y=>[0,1].filter(b=>!E[x].some((u,j)=>{let v=E[y][j^b];return (Wneed>>u&1)&&(forbid>>v&1)||(Wneed>>v&1)&&(forbid>>u&1)}))));
   fixed.forEach(([u,v],i)=>{m[i]=[u,v];partner[u]=v;partner[v]=u});
   rec(ALL^mask(fixed.flat()),fixed.length)
  }
  if(!mode)run([[8,11]]);else for(let u=12;u<15;u++)for(let v=15;v<18;v++)run([[8,u],[11,v]]);
  ck(found.size===expected[mode].size&&[...expected[mode].keys()].every(k=>found.has(k)),"missing keys");
  stats.push({mode,...count,expected:expected[mode].size,exactKeySetEquality:true,keys:[...found].sort()})
 }
 return {scope:"B2 complete finite two-mode enumeration, exact archive equality; true Y/W and U-mode premises required",stats}
}
if(typeof module!=="undefined")module.exports=audit;
if(typeof require!=="undefined"&&require.main===module){const fs=require("fs");console.log(JSON.stringify(audit(...process.argv.slice(2).map(p=>JSON.parse(fs.readFileSync(p,"utf8")))),null,2))}
