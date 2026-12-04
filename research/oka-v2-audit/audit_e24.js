// Independent E2/E4 full signed cover and phase/forest checks.
// D2xE2 and D2xE4, report 28 section 5.4. No author code executed.
"use strict";
const {ck}=require("./audit_a5_coverage.js");
const E=Array.from({length:13},(_,i)=>[i,i<6?(i+1)%6:6+(i-5)%7]).concat([[14,13],[13,15],[14,15]]);
const mask=xs=>xs.reduce((a,b)=>a|1<<b,0),ALL=(1<<16)-1,TL=mask([0,2,4]),TR=mask([1,3,5,13]),YN=TL|1<<9;
const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n};
const sgn=i=>i===15?-1:1;
function esign(p,q){if(!p||!q||p*q>0)return Math.sign(p||q);let v=BigInt(p)**4n-3n*BigInt(q)**4n;return Math.sign(p)*(v>0n?1:v<0n?-1:0)}
function lengthFilter(row){
 const cache=new Map;
 return m=>{
  let key=m.map(([a,b])=>[2*row[a]+ +(sgn(a)<0),2*row[b]+ +(sgn(b)<0)].sort((x,y)=>x-y).join(":")).sort().join(",");
  if(cache.has(key))return cache.get(key);
  function basis(skip){
   let adj=Array.from({length:8},()=>[]);
   for(let j=0;j<8;j++)if(j!==skip){let [a,b]=m[j],u=row[a],v=row[b],s=-sgn(a)*sgn(b);adj[u].push([v,s]);adj[v].push([u,s])}
   let c=new Int8Array(8),out=[];
   for(let u=0;u<8;u++)if(!c[u]){let q=[u],ok=true;c[u]=1;for(let i=0;i<q.length;i++)for(let [v,s] of adj[q[i]]){let x=c[q[i]]*s;if(!c[v]){c[v]=x;q.push(v)}else if(c[v]!==x)ok=false}
    if(ok){let v=new Int8Array(8),p=0,r=0;for(let j of q){v[j]=c[j];if(j<3)p+=2*v[j];else if(j<7)r+=v[j]}out.push({v,p,r})}}
   return out
  }
  let result=0;
  if(basis(-1).every(x=>!x.p&&!x.r)){result=2;for(let i=0;i<8&&result===2;i++){let [a,b]=m[i];for(let z of basis(i)){let c=z.v[row[a]]*sgn(a)+z.v[row[b]]*sgn(b);if(c&&esign(z.p,z.r)*Math.sign(c)<=0){result=1;break}}}}
  cache.set(key,result);return result
 }
}
function phase(m,b,kind,mirror){
 const off=[0,0,8,8,16,16,0,0,6,6,12,kind===2?18:12,18];
 let rows=[];
 for(let i=0;i<8;i++){
  const [e,f]=m[i];if(e>=13||f>=13)continue;
  let u=+(e>=6),v=+(f>=6),bit=((b>>i)&1)^(mirror*(u^v)),h=bit^1^u^v,s=1-2*h;
  let de=mirror&&u?12-off[e]:off[e],df=mirror&&v?12-off[f]:off[f];
  rows.push([-h,v-s*u,((df-s*de+12*bit)%24+24)%24])
 }
 ck(rows.some(([x,y,c])=>!x&&!y&&c===12),"no halfturn");
 ck(rows.some(([x,y])=>rows.some(([u,v])=>Math.abs(x*v-y*u)===1)),"no unit minor");
}
function audit(raw){
 const lines=raw.trim().split(/\r?\n/).map(s=>s.split(/\s+/)),expected=new Map;
 for(const l of lines){const k=l[0]+":"+l[1]+":"+l.slice(10).join(" ");ck(!expected.has(k),"archive duplicate");expected.set(k,+l[7])}
 const results=[];
 for(const kind of [2,4]){
  const SL=mask([6,8,10,kind===2?11:12]),SR=mask([7,kind===2?12:11]),U=kind===2?10:12;
  const row=[0,0,1,1,2,2,3,3,4,4,5,kind===2?6:5,6,7,7,7];
  const metric=lengthFilter(row),count={match:0,consistent:0,fixedPositive:0,signed:0,forest:0,phase:0,flags:0,phaseCharts:0},m=Array(8),found=new Set;
  const par=new Uint8Array(16),component=new Int32Array(16);
  const root=i=>{while(par[i]!==i){par[i]=par[par[i]];i=par[i]}return i};
  const opt=Array.from({length:16},(_,x)=>Array.from({length:16},(_,y)=>[0,1].filter(b=>!E[x].some((u,i)=>{let v=E[y][i^b];return (YN>>u&1)&&(SL>>v&1)||(SL>>u&1)&&(YN>>v&1)}))));
  function bits(i,b){
   if(i<8){let [x,y]=m[i];for(let v of opt[x][y])bits(i+1,b|(v<<i));return}
   for(let v=0;v<16;v++){par[v]=v;component[v]=0}
   for(let j=0;j<8;j++){let [x,y]=m[j],v=(b>>j)&1;par[root(E[x][0])]=root(E[y][v]);par[root(E[x][1])]=root(E[y][v^1])}
   for(let v=0;v<16;v++)component[root(v)]|=1<<v;
   let Y=component[root(0)];if((Y&YN)!==YN||Y&SL||pop(Y&TR)!==pop(Y&SR))return;
   let out=0;
   for(let c of component){if(!c||c===Y)continue;let n=pop(c&SL);if(n!==0&&n!==2||n===2&&pop(c&TR)!==pop(c&SR)+1)return;if(!n)out|=c}
   let key=kind+":"+b+":"+m.map(p=>p.join(",")).join(" ");
   ck(!found.has(key),"duplicate");found.add(key);
   let s=out?2:1;ck(expected.get(key)===s,"key or terminal mismatch "+key);count.signed++;
   if(s===1){count.forest++;count.flags+=32}
   else{
    count.phase++;for(let p=0;p<2;p++){phase(m,b,kind,p);count.phaseCharts++}
    ck(m.some(([a,b])=>a===15&&b<13||b===15&&a<13),"long edge not exterior")
   }
  }
  function complete(){count.match++;let s=metric(m);if(!s)return;count.consistent++;if(s===1)return;count.fixedPositive++;if(m.every(([x,y])=>opt[x][y].length))bits(0,0)}
  function rec(rem,i){if(!rem){complete();return}let x=31-Math.clz32(rem&-rem);rem^=1<<x;for(let w=rem;w;w&=w-1){let y=31-Math.clz32(w&-w);m[i]=[x,y];rec(rem^(1<<y),i+1)}}
  for(let j=13;j<16;j++){m[0]=[U,j];rec(ALL^mask([U,j]),1)}
  const want=[...expected.keys()].filter(x=>x.startsWith(kind+":"));ck(want.length===found.size&&want.every(k=>found.has(k)),"missing key");
  results.push({kind,...count,exactKeySetEquality:true,keys:[...found].sort()})
 }
 return {scope:"E2/E4 full finite model coverage, every terminal flag/phase condition checked; physical chart and Y/W entrance separate",results}
}
if(typeof module!=="undefined")module.exports=audit;
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(audit(require("fs").readFileSync(process.argv[2],"utf8")),null,2));
