// F11 audit of B10's full emitted records; no new layout enumerator.
// Node: node F-round11-audit.js path/to/one-flat-local.js path/to/two-flat-local.js
// Both B files must be at f8e5cc09310ff70ef2cdcbb9b7fe4a33656df278.
// In functions runtime, call audit(run1,run2).
const assert=(p,m)=>{if(!p)throw Error(m)};
const mod=x=>(x%8+8)%8;
const pair=(a,b)=>[a,b].sort().join('');
const bag=a=>a.slice().sort().join(',');
const sigmas=['1032','2301','3210'];
const fp=r=>r.reduce((n,z)=>n+z[0][6],0);
const fnv=s=>{let h=14695981039346656037n;for(let i=0;i<s.length;i++){h^=BigInt(s.charCodeAt(i));h=BigInt.asUintN(64,h*1099511628211n)}return h.toString(16).padStart(16,'0')};
function inspect(w,F){
 const T=new Map(),M=new Map(),D=new Map();
 function put(id,end,pl,row){assert(!T.has(id),'duplicate terminal');T.set(id,{end,pl,row})}
 w.p.forEach((r,i)=>r.forEach((e,j)=>put(i+':'+j,e,0,i)));
 w.s.forEach((r,i)=>r.forEach((e,j)=>put((i+8)+':'+j,e,1,i)));
 const longs=[];
 if(F===1){const pl=fp(w.rec)?0:1;w.vs.forEach((e,j)=>put('12:'+j,e,pl,-1));longs.push(['12:0','12:1','12:2'])}
 else {assert(w.variant.kind==='separate-long','F2 nonseparate emitted');w.variant.ts.forEach(([r,z,l,e,id])=>put(id,e,w.flats[r-12].pl,-1));longs.push(['L0','a0','b0'],['L1','a1','b1'])}
 for(const [color,u,v,a,ra,b,rb] of w.ds){
  assert(T.has(a)&&T.has(b)&&a!==b,'term ID');
  assert(T.get(a).end[ra][0]===color&&T.get(b).end[rb][0]===color,'endpoint color');
  assert(T.get(a).end[ra][1]===u&&T.get(b).end[rb][1]===v,'endpoint ID');
  if(M.has(a))assert(M.get(a)===b&&M.get(b)===a,'mate consistency');else{M.set(a,b);M.set(b,a)}
  assert(!D.has(a+':'+ra)&&!D.has(b+':'+rb),'duplicate flag');
  D.set(a+':'+ra,rb);D.set(b+':'+rb,ra);
 }
 assert(M.size===T.size&&D.size===2*T.size,'terminal full pairing');
 for(const [a,b] of M){assert(D.get(b+':'+D.get(a+':0'))===0&&D.get(b+':'+D.get(a+':1'))===1,'bijection');}
 const roots=w.p.map((r,i)=>r[0][0][2]?i:-1).filter(i=>i>=0);
 const actualRootGaps=roots.map((r,i)=>((roots[(i+1)%roots.length]-r+8)%8)).sort((a,b)=>a-b);
 const pcol=w.p.map(r=>r[0][0][0]),scol=w.s.map(r=>r[0][0][0]);
 const inverse=new Map(scol.map((c,i)=>[c,i]));
 assert(inverse.size===4,'singleton S');
 const slots=Array.from({length:4},()=>[null,null]),center=Array(4).fill(-1),virtual=new Map();
 const consumed=new Set(),longRows=[];
 for(let i=0;i<4;i++)if(w.s[i].length===2){slots[i]=[(i+8)+':0',(i+8)+':1'];center[i]=inverse.get(w.s[i][0][1][0]);}
 for(const [L,A,B] of longs){
  const mate=M.get(L),side=T.get(mate);
  if(side.pl!==1||side.row<0||w.s[side.row].length!==1)return {bad:'long-mate'};
  const i=side.row;assert(!slots[i][0],'slot already filled');
  consumed.add(L);consumed.add(mate);longRows.push(i);
  // A short outer end coincides with one actual long endpoint. Map it
  // through the simultaneous endpoint bijection to square end j.
  for(const t of [A,B]){
   const ends=T.get(t).end,le=T.get(L).end;
   const outer=ends.findIndex(e=>le.some(q=>q[1]===e[1]));
   assert(outer>=0,'short outer endpoint');
   const lr=le.findIndex(e=>e[1]===ends[outer][1]);
   const j=D.get(L+':'+lr);
   assert(slots[i][j]===null,'duplicate virtual slot');
   slots[i][j]=t;
   center[i]=inverse.get(ends[1-outer][0]);
   // virtual CCW role of outer endpoint is j, of center is 1-j.
   virtual.set(t,{row:i,flip:outer!==j});
  }
 }
 assert(slots.every(s=>s.every(Boolean))&&new Set(center).size===4,'four slots');
 const pp=[],pSlot=[],slotIndex=new Map(slots.flatMap((s,i)=>s.map((t,j)=>[t,[i,j]])));
 for(let i=0;i<8;i++){
  const t=i+':0',m=M.get(t),u=T.get(m);
  if(u.pl===0&&u.row>=0)pp.push(i);else pSlot.push(i);
 }
 if(pp.length!==4||pSlot.length!==4||pp.some(i=>pp.includes((i+1)%8)))return {bad:'alternation'};
 const low=slots.map(s=>s.findIndex(t=>{const u=T.get(M.get(t));return u.pl===0&&u.row>=0}));
 if(low.some(j=>j<0)||slots.some(s=>s.filter(t=>{const u=T.get(M.get(t));return u.pl===0&&u.row>=0}).length!==1))return {bad:'unit-slot'};
 if(new Set(low).size!==1)return {bad:'cyclic-slot'};
 const high=1-low[0];
 // sigma is map from high base corner to center. If low=1,
 // reverse the square index convention to compare with A49.
 const sigma=Array(4);
 for(let i=0;i<4;i++)sigma[(i+high)%4]=center[i];
 const sidx=sigmas.indexOf(sigma.join(''));if(sidx<0)return {bad:'involution'};
 for(let i=0;i<4;i++){
  const t=slots[i][high],m=M.get(t),j=slotIndex.get(m);
  if(!j||j[1]!==high||j[0]===i)return {bad:'high-pair'};
  const a=(i+high)%4,b=(j[0]+high)%4;
  assert(center[i]===b&&center[j[0]]===a,'high color pair');
 }
 const PPs=pp.filter(i=>i<T.get(M.get(i+':0')).row).map(i=>{const j=T.get(M.get(i+':0')).row;return [i,j,D.get(i+':0:0')===1?1:-1]});
 assert(PPs.length===2,'two PP pairs');
 const pptype=PPs.map(([i,j,d])=>(d===1?'P':'R')+Math.min(j-i,8-j+i)).sort().join(',');
 const axes=PPs.filter(t=>t[2]===-1).map(([i,j])=>mod(i+j+4));
 if(sidx===1)assert(pptype==='P4,R4'||(pptype==='R2,R2'&&axes[0]===axes[1]),'A49 sigma1 pattern');
 else assert(pptype==='P2,P2','A49 sigma0/2 pattern');
 // Effective exterior normals and endpoint roles after virtual transfer.
 function frame(t){const u=T.get(t);if(virtual.has(t)){const v=virtual.get(t);return [1,2*v.row,v.flip]}return [u.pl,u.pl?2*u.row:u.row,false]}
 const eff=[];
 for(const [t,m] of M)if(t<m&&!consumed.has(t)){
  assert(!consumed.has(m),'consumed pair');
  const [x,a,fa]=frame(t),[y,b,fb]=frame(m);
  const r=D.get(t+':0'),swap=Boolean(r)!==fa!==fb; // XOR of endpoint reversals
  eff.push({t,m,x,a,y,b,swap});
 }
 assert(eff.length===8,'effective pairs');
 const regimes={sameSign:[],finite4mod8:[],finite8:[],mixedInfinite:[]};
 // Gauging square by one actual relative group isometry can reverse
 // its cyclic order. Try BOTH signs, not a fake independent sign per row.
 for(const sgn of [1,-1])for(let k=0;k<8;k++){
  const words=eff.map(e=>{
   const a=e.x?mod(sgn*e.a+k):e.a,b=e.y?mod(sgn*e.b+k):e.b;
   const flip=e.swap!==(sgn===-1&&e.x!==e.y);
   const d=(e.x===e.y?-1:1)*(flip?-1:1),end=mod(b+(e.x===e.y?4:0));
   return [d,mod(end-d*a)]
  });
  if(words.every(([d,z])=>d===1)){
   regimes.sameSign.push([sgn,k]);
   regimes.finite8.push([sgn,k]);
   if(words.every(([d,z])=>z%2===0))regimes.finite4mod8.push([sgn,k])
  }
  if(words.every(([d,z])=>d===-1||z===0)&&new Set(words.filter(([d])=>d===-1).map(x=>x[1])).size<=1)regimes.mixedInfinite.push([sgn,k]);
 }
 const gapOK=roots.length===3&&actualRootGaps.join(',')==='2,3,3';
 // A46 excludes all-four-source-split. Before removing it, A49 PP
 // classification happens to hold on B records, but don't use its proof there.
 const Q=roots.length===3?w.rec.findIndex(r=>r[0][5]||r[0][6]):-1;
 assert(roots.length===4||Q>=0,'P interior junction');
 return {roots,gaps:actualRootGaps,gapOK,Q:Q<0?null:inverse.get(Q),Pflat:fp(w.rec),longRows,low:low[0],sigma:sigma.join(''),sidx,pptype,regimes,
  pcol:pcol.map(c=>inverse.get(c)).join(''),pp,eff};
}
function audit(run1,run2){
 const rows=[],summaries=[];
 for(const [F,run] of [[1,run1],[2,run2]]){
  let n=0;const seen=new Set(),profileCounts={},checks={},regimeCounts={};
  run(()=>{},true,w=>{
   n++;const hash=fnv(JSON.stringify(w));assert(!seen.has(hash),'record checksum collision/repetition');seen.add(hash);
   const id='F'+F+'-'+String(n).padStart(3,'0')+'-'+hash;
   const z=inspect(w,F),p=JSON.stringify(w.rec);
   if(!profileCounts[p])profileCounts[p]={count:0,A46:0,rigid:0,regimes:{sameSign:0,finite4mod8:0,finite8:0,mixedInfinite:0}};
   const q=profileCounts[p];q.count++;
   if(z.bad){checks[z.bad]=(checks[z.bad]||0)+1;rows.push({id,profile:p,bad:z.bad});return}
   q.rigid++;
   if(z.gapOK){q.A46++;for(const [r,v] of Object.entries(z.regimes))if(v.length){q.regimes[r]++;regimeCounts[r]=(regimeCounts[r]||0)+1}}
   checks[z.gapOK?'acceptedA46':'fourRoots']=(checks[z.gapOK?'acceptedA46':'fourRoots']||0)+1;
   rows.push({id,profile:p,...z});
  });
  assert(n===(F===1?120:480),'B10 baseline');
  summaries.push({F,n,checks,regimeCounts,profiles:Object.entries(profileCounts).map(([p,q])=>({profile:JSON.parse(p),...q}))});
 }
 return {summaries,rows};
}
if(typeof module!=='undefined'&&module.exports)module.exports={audit,inspect};
if(typeof require!=='undefined'&&require.main===module){
 const path=require('node:path');const [a,b]=process.argv.slice(2);
 console.log(JSON.stringify(audit(require(path.resolve(a)).run,require(path.resolve(b)).run),null,2));
}
