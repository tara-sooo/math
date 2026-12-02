#!/usr/bin/env node
// Exact integer support certificates for adaptive subdivisions.
// Usage: node scripts/generate-cones.mjs [cert1Extended|cert2|cert3|all] [node limit]
import fs from "node:fs";
import { pathToFileURL } from "node:url";
function parseCertificates(s) {
  let certs=["cert1","cert2","cert3"].map(name=>{
    let a=s.indexOf("def "+name+" : Certificate :="),b=s.indexOf("\ndef ",a+5),str=s.slice(a,b);
    let head=str.match(/⟨(\d+),\s*(\d+),\s*(\d+),\s*([^,]+),/);
    let terms=[...str.matchAll(/⟨⟨([^⟩]+)⟩,\s*⟨([^⟩]+)⟩,\s*([^,]+),\s*([^⟩]+)⟩/g)].map(m=>[...m.slice(1,3).map(x=>x.split(",").map(y=>Number(y.replace(/[()]/g,"")))),...m.slice(3).map(x=>BigInt(x.replace(/[() ]/g,"")))]);
    return {name,lo:BigInt(head[1]),hi:BigInt(head[2]),den:BigInt(head[3]),h0:BigInt(head[4].replace(/[() ]/g,"")),terms};
  });
  certs.push({...certs[0],name:"cert1Extended",lo:19964n,hi:20300n,den:100000n});
  return certs;
}
function generateModel(c,b){
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const bit=(n,i)=>(n>>i)&1;
  const terms=new Map();
  const linear=Array.from({length:4},()=>[0n,0n,0n,0n]);
  const scale=Array.from({length:4},(_,k)=>(k===0||k===3?1n:3n)*c.den**3n);
  const weight=(k,z)=>{let w=0n;for(let mask=0;mask<8;mask++){if(bit(mask,0)+bit(mask,1)+bit(mask,2)!==k)continue;let q=1n;for(let j=0;j<3;j++){let p=bit(mask,j)?c.hi:c.lo;q*=bit(z,j)?p:c.den-p}w+=q}return w};
  const ws=Array.from({length:8},(_,z)=>Array.from({length:4},(_,k)=>weight(k,z)));
  const add=(v,ws)=>{let g=v.reduce((a,x)=>gcd(a,Math.abs(x)),0);if(!g)return;let sign=v.find(x=>x!==0)<0?-1:1;v=v.map(x=>x/g*sign);let key=v.join(",");let t=terms.get(key);if(!t){t={v,w:[0n,0n,0n,0n]};terms.set(key,t)}for(let k=0;k<4;k++)t.w[k]+=ws[k]*BigInt(g)};
  const lift=(u,z)=>{let v=[0,0,0,0];for(let j=0;j<3;j++){let l=bit(z,j)?1:(bit(b,j)?1:-1);let r=bit(z,j)?1:-l;v[j]+=u[j]*l;v[j+1]+=u[j]*r}return v};
  for(let k=0;k<4;k++){
    const h=12n*c.h0;
    const base=[-200000n+h,-400000n-h,-400000n-h,-200000n+h];
    const v=linear[k];
    for(let i=0;i<4;i++)v[i]=scale[k]*(base[i]-12n);
    for(let z=0;z<8;z++){let u=lift([1,1,1],z);for(let i=0;i<4;i++)v[i]+=400000n*ws[z][k]*BigInt(u[i])}
  }
  for(const [v,w,f,h] of c.terms){for(const [u,hh] of [[v,h],[w,-h]]){
    add([...u,0],scale.map(s=>s*(-3n*f+12n*hh)));
    add([0,...u],scale.map(s=>s*(-3n*f-12n*hh)));
    for(let z=0;z<8;z++)add(lift(u,z),ws[z].map(w=>6n*f*w));
  }}
  const ts=[...terms.values()].filter(t=>t.w.some(w=>w!==0n));
  const norm=scale.map(s=>Number(1200000n*s));
  return {linear,ts,lf:linear.map((v,k)=>v.map(x=>Number(x)/norm[k])),tf:ts.map(t=>t.w.map((w,k)=>Number(w)/norm[k]))};
}
function generate(c,limit=30000) {
  const S=12*2**30;
  const dot=(u,v)=>u[0]*v[0]+u[1]*v[1]+u[2]*v[2]+u[3]*v[3];
  const perms=[];function perm(p){if(p.length===4){perms.push(p);return}for(let i=0;i<4;i++)if(!p.includes(i))perm([...p,i])}perm([]);
  let stats={name:c.name,nodes:0,leaves:0,maxDepth:0,exactFails:0,completedRoots:0,frontier:0,minLower:null};
  const roots=[],models=Array.from({length:8},(_,b)=>generateModel(c,b));
  for(const p of perms){
    const b=[0,1,2].reduce((s,j)=>s+(p.indexOf(j)<p.indexOf(j+1)?1<<j:0),0);
    const m=models[b],n=m.ts.length;const cache=new Map();
    function vertex(x){const key=x.join(",");let v=cache.get(key);if(v)return v;let ds=new Float64Array(n),gap=m.lf.map(l=>dot(l,x)/S);for(let i=0;i<n;i++){let d=ds[i]=dot(m.ts[i].v,x);for(let k=0;k<4;k++)gap[k]+=m.tf[i][k]*Math.abs(d)/S}v={x,ds,gap};if(cache.size>15000)cache.clear();cache.set(key,v);return v}
    function lower(vs,signs){let lo=vs.map(v=>v.gap.slice());for(let i=0;i<n;i++){let sign=signs[i];for(let j=0;j<4;j++){let d=vs[j].ds[i];let loss=(Math.abs(d)-sign*d)/S;if(loss===0)continue;for(let k=0;k<4;k++)if(m.tf[i][k]>0)lo[j][k]-=m.tf[i][k]*loss}}return lo}
    // Cache exact gap values per vertex; only sign-disagreement losses
    // need to be subtracted for each new cone. This is algebraically
    // identical to the original full signed support calculation.
    function exactGap(v) {
      if(v.eg)return v.eg;
      const x=v.x.map(BigInt),g=m.linear.map(l=>l.reduce((s,y,i)=>s+y*x[i],0n));
      for(let i=0;i<n;i++){
        const d=BigInt(Math.abs(v.ds[i]));
        if(d===0n)continue;
        for(let k=0;k<4;k++)g[k]+=m.ts[i].w[k]*d;
      }
      return v.eg=g;
    }
    function exact(vs,signs){
      for(const v of vs){
        const lo=exactGap(v).slice();
        for(let i=0;i<n;i++){
          const d=v.ds[i];
          if(d*signs[i]>=0)continue;
          const loss=2n*BigInt(Math.abs(d));
          for(let k=0;k<4;k++){
            const w=m.ts[i].w[k];
            if(w>0n)lo[k]-=w*loss;
          }
        }
        if(lo.some(x=>x<0n))return false;
      }
      return true;
    }
    const rootV=Array.from({length:4},(_,j)=>{let x=[0,0,0,0];for(let t=0;t<=j;t++)x[p[t]]=S/(j+1);return vertex(x)});
    const tree=[];const stack=[{vs:rootV,depth:0}];
    while(stack.length&&stats.nodes<limit){
      const {vs,depth}=stack.pop();stats.nodes++;stats.maxDepth=Math.max(stats.maxDepth,depth);
      const signs=Array.from({length:n},(_,i)=>vs.reduce((s,v)=>s+v.ds[i],0)>=0?1:-1);
      let lo=lower(vs,signs);let min=Math.min(...lo.flat());
      if(min>=-1e-11&&exact(vs,signs)){tree.push(-1);stats.leaves++;stats.minLower=stats.minLower===null?min:Math.min(stats.minLower,min);continue}
      if(min>=-1e-11)stats.exactFails++;
      let iBest=0,jBest=1,best=-1;
      for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
        // Bisect the edge with the greatest length, guaranteeing refinement.
        let d=vs[i].x.reduce((s,x,k)=>s+((x-vs[j].x[k])/S)**2,0);
        if(d>best){best=d;iBest=i;jBest=j}
      }
      let mid=vs[iBest].x.map((x,k)=>(x+vs[jBest].x[k])/2);
      if(!mid.every(Number.isSafeInteger)||depth>=90){stats.frontier+=stack.length+1;return {stats,roots,unfinished:{order:p,b,tree,depth,reason:"coordinate precision"}}}
      let v=vertex(mid),left=vs.slice(),right=vs.slice();left[jBest]=v;right[iBest]=v;
      tree.push(iBest*4+jBest);stack.push({vs:right,depth:depth+1},{vs:left,depth:depth+1});
    }
    if(stack.length){stats.frontier+=stack.length;return {stats,roots,unfinished:{order:p,b,tree,reason:"node budget"}}}
    roots.push({order:p,b,tree});stats.completedRoots++;
  }
  return {stats,roots};
}
export { parseCertificates, generateModel, generate };
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
const certs=parseCertificates(fs.readFileSync(new URL("../RandomPascal/Certificate.lean",import.meta.url),"utf8"));
const name=process.argv[2]||"all",limit=Number(process.argv[3]||3000000);
for(const c of certs.filter(c=>name==="all"?c.name!=="cert1":c.name===name)){const result=generate(c,limit);console.log(JSON.stringify(result.stats));fs.writeFileSync(c.name+".cones.json",JSON.stringify(result));if(result.unfinished)process.exitCode=1;}

}
