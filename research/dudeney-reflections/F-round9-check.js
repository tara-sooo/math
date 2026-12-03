// F9 independent exact finite regressions. Run: node F-round9-check.js
// Not a kernel proof, not a physical dissection enumerator.
function meshTest(){
 const tris=[];
 for(let x=0;x<2;x++)for(let y=0;y<2;y++){
  const a=x+3*y,b=a+1,d=a+3,c=d+1;
  tris.push(...((x+y)%2?[[a,b,d],[b,c,d]]:[[a,b,c],[a,c,d]]));
 }
 const keys=new Map(),edges=[],faces=[];
 for(let i=0;i<8;i++)for(let j=0;j<3;j++){
  const uv=[tris[i][j],tris[i][(j+1)%3]].sort((a,b)=>a-b),k=uv.join(',');
  if(!keys.has(k)){keys.set(k,edges.length);edges.push(uv);faces.push([])}
  faces[keys.get(k)].push(i)
 }
 for(const f of faces)if(f.length===1)f.push(8);
 const maskOf=(b)=>faces.reduce((m,[i,j],e)=>m|((((b>>i)^(b>>j))&1)<<e),0);
 const boundaries=new Set(Array.from({length:256},(_,b)=>maskOf(b)));
 let even=0;for(let m=0;m<(1<<edges.length);m++){
  let p=0;for(let e=0;e<edges.length;e++)if(m&(1<<e))for(const v of edges[e])p^=1<<v;
  if(!p){even++;if(!boundaries.has(m))throw Error('not surjective')}
 }
 if(boundaries.size!==256||even!==256)throw Error('parity basis');
 const adj=Array.from({length:9},()=>[]);
 for(const [i,j] of faces){adj[i].push(j);adj[j].push(i)}
 function connected(a){
  const s=new Set(a),seen=new Set(),todo=[a[0]];
  while(todo.length){const i=todo.pop();if(seen.has(i))continue;seen.add(i);for(const j of adj[i])if(s.has(j))todo.push(j)}
  return seen.size===a.length
 }
 const all=Array.from({length:9},(_,i)=>i);
 let surj=0,eligible=0,disconn=0,holes=0;
 for(let z=0;z<3**8;z++){
  let v=z;const lab=[];for(let i=0;i<8;i++){lab.push(v%3);v=Math.floor(v/3)}
  if(new Set(lab).size!==3)continue;surj++;lab.push(-1);
  let bad=false;
  for(let c=0;c<3;c++){
   const own=all.filter(i=>lab[i]===c),out=all.filter(i=>lab[i]!==c);
   if(!connected(own)){disconn++;bad=true;break}
   if(!connected(out)){holes++;bad=true;break}
  }
  if(bad)continue;eligible++;
  let cut=0;
  for(let c=0;c<3;c++){
   const b=all.filter(i=>lab[i]===c).reduce((m,i)=>m|(1<<i),0),m=maskOf(b);
   for(const n of boundaries)if((n&m)===n&&n!==0&&n!==m)throw Error('nonminimal owner');
   cut|=m;
  }
  const verts=new Set(),degree={};let ne=0;for(let e=0;e<edges.length;e++)if(cut&(1<<e)){
   ne++;for(const u of edges[e]){verts.add(u);degree[u]=(degree[u]||0)+1}
  }
  if(ne+1!==verts.size+3)throw Error('cut Euler');
  // Every even mask supported on cut equals a choice of owner bits.
  let num=0;for(const n of boundaries)if((n&cut)===n)num++;
  if(num!==8)throw Error('cut support');
 }
 if(surj!==5796||eligible!==336||disconn!==5460||holes!==0)throw Error('mesh counts');
 return {vertices:9,edges:edges.length,triangles:8,evenMasks:even,surj,eligible,disconn,holes};
}
const counts=(a)=>{const m={};for(const x of a)m[x]=(m[x]||0)+1;return m};
const pair=(a,b)=>[a,b].sort().join('');
function perms(a){const m=counts(a),out=[];function go(p){if(p.length===a.length){out.push(p);return;}for(const k of Object.keys(m))if(m[k]){m[k]--;go([...p,k]);m[k]++}}go([]);return out}
function srcBags(a){const m=new Map();for(const p of perms(a)){const z=counts(p.map((c,i)=>pair(c,p[(i+1)%p.length])));const k=JSON.stringify(Object.entries(z).sort());m.set(k,z)}return [...m.values()]}
function test(source,square,f,roots){
 const bags=srcBags(source);let layouts=0,matchings=0,pass=0;
 for(const s of perms(square))for(const r of perms(roots)){
  // Whole side s[0]--s[1], three rooted sides. Its only possible mate
  // is the long at the sole flat, with length 1. Two shorts sum 1.
  const row=[];
  for(let i=0;i<3;i++)row.push([pair(s[i+1],r[i]),pair(r[i],s[(i+2)%4])]);
  row.push([pair(s[0],f),pair(s[1],f)]);
  const c=row.flat(),shared=[...r,f],outer=[[s[1],s[2]],[s[2],s[3]],[s[3],s[0]],[s[0],s[1]]];
  layouts++;
  const mate=Array(8).fill(-2),used={};
  function finish(){
   matchings++;
   // Row complement x->1-x, equality from pair. Any path between fixed b
   // endpoints must have even number of complements since b != 1/2.
   const seen=new Set();
   for(let i=0;i<8;i++)if(mate[i]===-1&&!seen.has(i)){
    let j=i,n=0;
    while(true){seen.add(j);j^=1;seen.add(j);n++;if(mate[j]===-1)break;j=mate[j]}
    if(n%2)return;
   }
   // Free alternating cycles have solution 1/2, no additional positivity
   // obstruction in this scalar relaxation. Remaining P sides pair by color.
   if(!bags.some(b=>Object.keys({...b,...used}).every(k=>((b[k]||0)-(used[k]||0))>=0&&((b[k]||0)-(used[k]||0))%2===0)))return;
   pass++
  }
  function go(){
   const i=mate.indexOf(-2);if(i<0){finish();return}
   mate[i]=-1;used[c[i]]=(used[c[i]]||0)+1;go();used[c[i]]--;if(!used[c[i]])delete used[c[i]];
   for(let j=i+1;j<8;j++)if(mate[j]===-2&&c[i]===c[j]){
    const a=i>>1;
    // A39 forced closed trace at common root with distinct other color.
    if((j>>1)===a&&outer[a][0]===outer[a][1]&&outer[a][0]!==shared[a])continue;
    mate[i]=j;mate[j]=i;go();mate[j]=-2;
   }mate[i]=-2;
  }go()
 }
 return {bags:bags.length,layouts,matchings,pass};
}
const a=test('AAAABBDD'.split(''),'BDCC'.split(''),'C','ABD'.split(''));
const b=test('AABBCCDD'.split(''),'ABCD'.split(''),'D','ABC'.split(''));
if(a.pass!==0||b.pass!==60)throw Error('one-flat scalar regression');
console.log(JSON.stringify({mesh:meshTest(),oneFlatA2BC:a,oneFlatB4:b},null,2));
