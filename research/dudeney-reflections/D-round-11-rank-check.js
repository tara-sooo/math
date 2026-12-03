// D11 surface/rank regression; exact integer arithmetic in Q(sqrt2).
// Run with B10 --emit JSONL files and sibling D-round-11-filter.js.
// This verifies finite record consequences, not the topological theorem.
'use strict';
function checkRank(all,analyze,profile){
 const mod=x=>(x%8+8)%8;
 // Coordinates scaled by 2, each pair (r,s) means r+s sqrt2.
 const dirs=[[2,0,0,0],[0,1,0,1],[0,0,2,0],[0,-1,0,1],[-2,0,0,0],[0,-1,0,-1],[0,0,-2,0],[0,1,0,-1]];
 const add=(u,v)=>u.map((x,i)=>x+v[i]),dbl=u=>u.map(x=>2*x);
 const mul=(a,b)=>[a[0]*b[0]+2*a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
 const independent=(u,v)=>{const a=mul(u.slice(0,2),v.slice(2)),b=mul(v.slice(0,2),u.slice(2));return a.some((x,i)=>x!==b[i])};
 const stats={F1:0,F2:0,rigid:0,vertices:{},finite:0,same:0,infinite:0,alignments:0,rank4:0,profile:{}};
 const ids=[];
 function twoVectors(pairs,angle){
   if(pairs.length!==2)throw Error("two pairs required");
   const rel=pairs.map(e=>{
     const d=e.swap?1:-1,i=mod(angle(e.x)),j=mod(angle(e.y));
     return {d,i,j,g:mod(j+4-d*i)};
   });
   const opposite=rel.every(e=>mod(e.i-e.j)===4);
   if(opposite){
     if(rel.filter(e=>e.d===-1).length>1)throw Error("distinct reflection axes");
     return rel.map(e=>e.d===1?dirs[e.j]:dbl(dirs[e.j]));
   }
   if(!rel.every(e=>e.d===-1&&[2,6].includes(mod(e.i-e.j)))||rel[0].g!==rel[1].g)
      throw Error("not common-axis adjacent pair");
   // Orient the two reflection maps to opposite destinations; inverses
   // preserve the same linear reflection. The first square and the
   // difference of the two centered displacements give the witnesses.
   const e=rel[0],f=rel[1];if(![f.i,f.j].includes(mod(e.j+4)))throw Error("no opposite destination");
   return [dbl(dirs[e.j]),add(dirs[e.j],dirs[mod(e.g-e.j)])];
 }
 for(const {F,index,r} of all){
   stats["F"+F]++;const z=analyze(r,F);
   if(!z.rigid)throw Error("D59 rigidity");
   stats.rigid++;
   // Build vertex link incidence graph. Each marked polygon vertex is
   // incident to two side flags; edge identification pairs those flags.
   const adj=new Map(),addEdge=(a,b)=>{if(!adj.has(a))adj.set(a,[]);adj.get(a).push(b)};
   for(const e of z.edges)for(let j=0;j<2;j++){
     const a=e.x.points[j],b=e.y.points[j^e.swap];addEdge(a,b);addEdge(b,a);
   }
   if(adj.size!==16||[...adj.values()].some(a=>a.length!==2))throw Error("link degree");
   let c=0;const seen=new Set();
   for(const v of adj.keys())if(!seen.has(v)){c++;const todo=[v];seen.add(v);
     for(let j=0;j<todo.length;j++)for(const w of adj.get(todo[j]))if(!seen.has(w)){seen.add(w);todo.push(w)}
   }
   if(c<4)throw Error("fewer than four vertex colors");
   stats.vertices[c]=(stats.vertices[c]??0)+1;
   if(z.modes.holFinite.length)stats.finite++;
   if(z.modes.holSame.length)stats.same++;
   if(!z.modes.holInfinite.length)continue;
   stats.infinite++;
   const pp=z.edges.filter(e=>e.x.row<8&&e.y.row<8),ss=z.edges.filter(e=>e.x.row>=8&&e.y.row>=8);
   for(const [s,k] of z.modes.holInfinite){
     stats.alignments++;
     const angle=t=>t.row<8?t.row:s*2*(t.row-8)+k;
     if(!independent(...twoVectors(pp,angle))||!independent(...twoVectors(ss,angle)))throw Error("rank witness");
   }
   stats.rank4++;const p=profile(r),key=F+":"+p;
   stats.profile[key]=(stats.profile[key]??0)+1;
   ids.push({F,index,profile:p,align:z.modes.holInfinite});
 }
 return {stats,ids};
}
if(typeof module!=="undefined"&&module.exports)module.exports={checkRank};
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),{analyze,profile}=require("./D-round-11-filter.js"),all=[];
 for(let F=1;F<=2;F++){
  let index=0;for(const line of fs.readFileSync(process.argv[F+1],"utf8").split(/\r?\n/).filter(Boolean)){
   const {candidate:r}=JSON.parse(line);if(r)all.push({F,index:++index,r});
  }
  if(index!==(F===1?120:480))throw Error("B10 count");
 }
 const {stats,ids}=checkRank(all,analyze,profile);
 console.log(JSON.stringify(stats));
 for(const id of ids)console.log(JSON.stringify(id));
}
