// F10 exact independent regressions: convex-cell star, and 4B two-flat terminal colors.
// Node, no packages. These are finite models, not a Lean or physical dissection proof.
const assert=(p,msg)=>{if(!p)throw Error(msg)};
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){const c=a%b;a=b;b=c}return a};
const pt=(x,y,w=1n)=>{let p=[BigInt(x),BigInt(y),BigInt(w)];const d=p.reduce(gcd,0n);p=p.map(z=>z/d);if(p[2]<0n)p=p.map(z=>-z);return p};
const key=p=>p.join(',');
const val=(l,p)=>l.reduce((s,x,i)=>s+x*p[i],0n);
const cross=(a,b,c)=>a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);
function clip(poly,l,sg){
 const out=[];const push=p=>{if(!out.length||key(out.at(-1))!==key(p))out.push(p)};
 for(let i=0;i<poly.length;i++){
  const a=poly[i],b=poly[(i+1)%poly.length],x=sg*val(l,a),y=sg*val(l,b);
  if(x>=0n)push(a);
  if(x*y<0n){const z=a.map((v,j)=>x*b[j]-y*v);push(pt(...z))}
 }
 if(out.length>1&&key(out[0])===key(out.at(-1)))out.pop();
 if(out.length<3||!out.some((p,i)=>cross(p,out[(i+1)%out.length],out[(i+2)%out.length])!==0n))return [];
 return out;
}
function stars(cells){
 const es=new Map(),vs=new Map(),ext=cells.length;
 cells.forEach((c,i)=>c.forEach((p,j)=>{
  const u=key(p),v=key(c[(j+1)%c.length]);assert(u!==v,'zero edge');
  const e=[u,v].sort().join(';');if(!es.has(e))es.set(e,{uv:[u,v],faces:[]});es.get(e).faces.push(i);
  if(!vs.has(u))vs.set(u,new Set());vs.get(u).add(i);
 }));
 const dual=Array.from({length:ext+1},()=>new Set());
 const starAdj=new Map([...vs].map(([v])=>[v,[]]));
 for(const {uv,faces} of es.values()){
  assert(faces.length===1||faces.length===2,'nonmanifold edge');
  if(faces.length===1){faces.push(ext);for(const v of uv)vs.get(v).add(ext)}
  const [a,b]=faces;assert(a!==b,'repeated face');dual[a].add(b);dual[b].add(a);
  for(const v of uv)starAdj.get(v).push([a,b])
 }
 assert(es.size+1===vs.size+cells.length,'mesh Euler');
 for(const [v,F] of vs){
  const seen=new Set(),q=[[...F][0]];while(q.length){const a=q.pop();if(seen.has(a))continue;seen.add(a);
   for(const [i,j] of starAdj.get(v)){if(i===a)q.push(j);if(j===a)q.push(i)}}
  assert(seen.size===F.size&&[...F].every(f=>seen.has(f)),'star failure');
 }
 return {V:vs.size,E:es.size,C:cells.length,stars:vs.size};
}
function starRegression(){
 let cells=[[pt(0,0),pt(4,0),pt(4,4),pt(0,4)]],out=[stars(cells)];
 const lines=[[1,0,-2],[0,1,-2],[1,-1,0],[1,1,-4],[1,0,0],[1,1,0],[1,0,-1],[1,0,-3],[1,2,-3],[1,0,-2]];
 for(const l0 of lines){const l=l0.map(BigInt);cells=cells.flatMap(c=>[-1n,1n].map(s=>clip(c,l,s)).filter(x=>x.length));out.push(stars(cells))}
 return out;
}
const pair=(a,b)=>[a,b].sort().join(''),cnt=xs=>xs.reduce((m,x)=>(m[x]=(m[x]||0)+1,m),{});
function* perm(a){if(!a.length){yield [];return}for(const x of new Set(a)){const b=a.slice();b.splice(b.indexOf(x),1);for(const s of perm(b))yield [x,...s]}}
function twoFlat(){
 const bags=new Map();
 for(const p of perm([0,0,1,1,2,2,3,3])){const z=cnt(p.map((c,i)=>pair(c,p[(i+1)%8])));bags.set(JSON.stringify(Object.entries(z).sort()),z)}
 // S cyclic colors 0,1,2,3; whole sides 01,23. Two isolated unit virtual longs,
 // flat colors f,g respectively; roots r,s in remaining sides 12,30.
 let layouts=0,matchings=0,pass=[];
 for(let f=0;f<4;f++)for(let g=0;g<4;g++)if(f!==g)for(const [r,s] of perm([0,1,2,3].filter(x=>x!==f&&x!==g))){
  const a=[[pair(1,r),pair(r,2)],[pair(3,s),pair(s,0)],[pair(0,f),pair(f,1)],[pair(2,g),pair(g,3)]],c=a.flat(),mate=Array(8).fill(-2),used={};layouts++;
  function finish(){matchings++;
   if(![...bags.values()].some(b=>Object.keys({...b,...used}).every(k=>((b[k]||0)-(used[k]||0))>=0&&((b[k]||0)-(used[k]||0))%2===0)))return;
   // A row sums 1. Paired intervals equal. Path between fixed b endpoints
   // must have even # complements (b!=1/2). Free cycle can be 1/2.
   const seen=new Set();for(let i=0;i<8;i++)if(mate[i]===-1&&!seen.has(i)){let j=i,n=0;while(true){seen.add(j);j^=1;seen.add(j);n++;if(mate[j]===-1)break;j=mate[j]}if(n%2)return}
   pass.push({f,g,r,s,a,mate:[...mate],used:{...used}})
  }
  function go(){const i=mate.indexOf(-2);if(i<0){finish();return}mate[i]=-1;used[c[i]]=(used[c[i]]||0)+1;go();used[c[i]]--;if(!used[c[i]])delete used[c[i]];for(let j=i+1;j<8;j++)if(mate[j]===-2&&c[i]===c[j]){mate[i]=j;mate[j]=i;go();mate[i]=-1;mate[j]=-2}mate[i]=-2}
  go()
 }
 assert(bags.size===81&&layouts===24&&matchings===90&&pass.length===10,'two-flat counts');
 // D53 generic N=4 mod8: the only allowed source cyclic color bag (up to rotation).
 const P=[1,0,2,1,3,2,0,3],b=cnt(P.map((c,i)=>pair(c,P[(i+1)%8])));
 const generic=pass.filter(({used})=>Object.keys({...b,...used}).every(k=>((b[k]||0)-(used[k]||0))>=0&&((b[k]||0)-(used[k]||0))%2===0));
 assert(generic.length===2,'generic quotient count');
 return {bags:bags.size,layouts,matchings,pass,generic};
}
function crossedSmallShorts(){
 // Whole sides {f,u},{g,v} with f,g flat colors and u,v root colors;
 // two equal small shorts {f,v},{g,u}. Each must mate one proper interval
 // of each rooted side, leftover pair colors must coincide.
 let layouts=0,pass=0;const [f,u,g,v]=[0,1,2,3];
 for(const S of [[f,u,g,v],[f,u,v,g]])for(const [r,s] of [[u,v],[v,u]]){
  layouts++;const rows=[[pair(S[1],r),pair(r,S[2])],[pair(S[3],s),pair(s,S[0])]];
  for(const i of [0,1])for(const j of [0,1]){
   const a=[rows[0][i],rows[1][j]].sort().join('/'),b=[pair(f,v),pair(g,u)].sort().join('/');
   if(a===b&&rows[0][i^1]===rows[1][j^1])pass++
  }
 }
 assert(pass===0,'crossed small-short colors');return {layouts,pass}
}
console.log(JSON.stringify({star:starRegression(),twoFlat:twoFlat(),crossedSmallShorts:crossedSmallShorts()},null,2));
