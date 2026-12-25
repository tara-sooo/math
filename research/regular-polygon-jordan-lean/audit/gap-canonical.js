"use strict";
/* Independent finite audit for the triangle-square and triangle-hexagon
   negative rows. A successful run is not kernel evidence. See GapFast,
   GapCensus, GapExclude and the separately checked Lean sheets. */
const shapeTable34 = [[[0,0,2,1],[0,2,1,0],[0,2,1,0],[3,0,1,0]],[[0,0,2,1],[0,2,1,0],[3,2,0,0]],[[0,0,2,1],[0,4,0,0],[3,0,1,0]],[[0,2,1,0],[0,2,1,0],[3,0,1,1]],[[0,2,1,0],[0,2,1,1],[3,0,1,0]],[[0,2,1,0],[3,2,0,1]],[[0,2,1,1],[3,2,0,0]],[[0,4,0,0],[3,0,1,1]],[[0,4,0,1],[3,0,1,0]]];
const shapeTable36 = [[[0,0,2,1],[0,3,0,0],[0,3,0,0],[3,0,1,0]],[[0,0,2,1],[0,3,0,0],[1,2,1,0],[2,1,0,0]],[[0,3,0,0],[0,3,0,0],[3,0,1,1]],[[0,3,0,0],[0,3,0,1],[3,0,1,0]],[[0,3,0,0],[1,2,1,0],[2,1,0,1]],[[0,3,0,0],[1,2,1,1],[2,1,0,0]],[[0,3,0,1],[1,2,1,0],[2,1,0,0]]];
function allocations(sh) {
 if (!sh.length) return [[]];
 const [[r,v,w,n],...tail]=sh, rest=allocations(tail),out=[];
 for(let i=0;i<=w;i++) for(const ys of rest) out.push([[r+i,v+w-i,!!n],...ys]);
 return out;
}
function stage(sh,D) {
  let l=D.reduce((s,t)=>s+t[0],0),r=D.reduce((s,t)=>s+t[1],0),u=D.filter(x=>x[0]&&x[1]),d=u.reduce((s,x)=>s+x[0],0),e=u.reduce((s,x)=>s+x[1],0);
  let cap=(d,l)=>d>0&&d<l?d-1:d;
  let ok=Array.from({length:Math.min(l,r)+1},(_,x)=>x).some(c=>(l-c)%2===0&&(r-c)%2===0&&c<=cap(d,l)&&c<=cap(e,r)&&(c>0||(u.some(x=>x[2])&&u.every(x=>x[2])))&&(c>=2||u.every(x=>x[2]||(x[0]>1&&x[1]>1)))&&l>3&&(l!==4||c<=2));
  if(!ok)return null;
  function words(q){let out=[];function rec(a){if(q.every(x=>!x)){out.push(a);return;}for(let i=0;i<q.length;i++)if(q[i]&&(a.length||i%2)){q[i]--;rec(a.concat(i));q[i]++;}}rec([]);return out;}
  function canon(w){let s=w.join('');for(let rev=0;rev<=1;rev++){let z=rev?w.slice().reverse():w.slice();for(let k=0;k<w.length;k++){if(z[0]%2&&z.join('')<s)return false;z.push(z.shift());}}return true;}
  function sign(w,src){let ss=0n;for(let k=0;k<w.length;k++){let x=w[k],y=w[(k+1)%w.length],u=x>>1,v=y>>1,idx=(src&&x%2&&y%2?32:0)+Math.min(u,v)*8+Math.max(u,v);ss^=1n<<BigInt(idx);}return String(ss);}
  let qs=sh.flatMap(([r,v,w,g],i)=>[D[i][0]-r,r]),qo=sh.flatMap(([r,v,w,g],i)=>[D[i][1]-v,v]),A0=words(qs.slice()),B0=words(qo.slice()),A=A0.filter(canon),B=B0.filter(canon),L=A0.length<=B0.length,small=L?A:B;
  let K=Array.from(new Set(small.map(w=>sign(w,L))));if(L)B=B.filter(w=>K.includes(sign(w,false)));else A=A.filter(w=>K.includes(sign(w,true)));
  let ps=A.flatMap(a=>B.filter(b=>sign(a,true)===sign(b,false)).map(b=>[a,b]));return {qs,qo,L,A,B,K,ps,raw:[A0.length,B0.length]};
}

function countTerminals(sh,ys,a,b) {
 const m=3,l=a.length,k=l+b.length,s=a.concat(b),color=s.map(i=>i>>1),
   succ=s.map((_,i)=>i+1===l?0:i+1===k?l:i+1);
 let c=0; const row=s.map(x=>c+=x%2),types=new Map(),sizes=sh.map(x=>x[0]+x[1]+x[2]);
 for(let i=0;i<k;i++) {
   const j=succ[i],u=color[i],v=color[j],key=(i<l&&s[i]%2&&s[j]%2?32:0)+Math.min(u,v)*8+Math.max(u,v);
   if(!types.has(key))types.set(key,[]);types.get(key).push(i);
 }
 let leaves=0,survivors=0;
 function leaf(ps) {
   const both=ys.some(([u,v,n])=>n&&u>0&&v>0);
   if(!both&&!ps.some(([i,j])=>(i<l)!==(j<l)))return false;
   const g=Array.from({length:k},()=>new Set()), rr=Array.from({length:k+1},()=>new Set());
   for(const [i,j] of ps){
     rr[row[i]].add(row[j]);rr[row[j]].add(row[i]);
     for(const x of [i,succ[i]])for(const y of [j,succ[j]])if(color[x]===color[y]){g[x].add(y);g[y].add(x);}
   }
   for(let i=0;i<k;i++)if(!sh[color[i]][3]){
     if(sizes[color[i]]>1&&[...g[i]].every(x=>x===i))return false;
     if(sizes[color[i]]>2)for(let j=i+1;j<k;j++)if(color[j]===color[i]
       && [...g[i],...g[j]].every(x=>x===i||x===j))return false;
   }
   for(let u=1;u<=m;u++)if(rr[u].size>0&&rr[u].size<=2&&
     [...rr[u]].every(v=>v>m&&rr[v].size===1&&rr[v].has(u)))return false;
   return true;
 }
 const blocks=[...types.values()];
 function take(t,rem,ps){
   if(t===blocks.length){leaves++;if(leaf(ps))survivors++;return;}
   if(!rem.length){take(t+1,blocks[t+1]||[],ps);return;}
   const i=rem[0];for(let j=1;j<rem.length;j++)take(t,rem.slice(1,j).concat(rem.slice(j+1)),ps.concat([[i,rem[j]]]));
 }
 take(0,blocks[0]||[],[]);return [leaves,survivors];
}
function audit(tabs) {
 let total={rawAllowed:0,capPairs:0,perfectMatchings:0,survive:0};
 const shapeRows=tabs.map((sh,i)=>{
    let row={shape:i,allocations:0,rawAllowed:0,capPairs:0,perfectMatchings:0,survive:0};
    for(const ys of allocations(sh)){
      const t=stage(sh,ys);if(!t)continue;row.allocations++;row.rawAllowed+=t.raw[0]*t.raw[1];row.capPairs+=t.ps.length;
      for(const [a,b] of t.ps){const [n,s]=countTerminals(sh,ys,a,b);row.perfectMatchings+=n;row.survive+=s;}
    }
    for(const key of Object.keys(total))total[key]+=row[key];return row;
 });
 return {shapeRows,total};
}
function run(){return {"3,4":audit(shapeTable34),"3,6":audit(shapeTable36)};}
if (typeof require!=="undefined" && require.main===module) {
 const d=run();console.log(JSON.stringify(d,null,2));
 if(d["3,4"].total.survive||d["3,6"].total.survive)process.exitCode=1;
}
