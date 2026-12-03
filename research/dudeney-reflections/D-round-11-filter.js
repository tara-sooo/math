// D11: consume exact B10 emitted candidate records (JSONL); no new geometry census.
// Usage: node D-round-11-filter.js F1.jsonl F2.jsonl
// Or require(...).analyze(record,F). All angle arithmetic in units pi/4.
'use strict';
function analyze(r,F){
 const mod=x=>(x%8+8)%8,id=(row,j)=>row+":"+j,terms=new Map(),pair=new Map();
 for(let row=0;row<12;row++)(row<8?r.p[row]:r.s[row-8]).forEach((e,j)=>terms.set(id(row,j),{e,row,j}));
 if(F===1)r.vs.forEach((e,j)=>terms.set(id(12,j),{e,row:12,j}));
 else for(const [row,z,l,e,key] of r.variant.ts)terms.set(key,{e,row,j:z});
 for(const [c,a,b,t,i,u,j] of r.ds){
   if(!pair.has(t))pair.set(t,{mate:u,perm:[]});
   if(!pair.has(u))pair.set(u,{mate:t,perm:[]});
   if(pair.get(t).mate!==u||pair.get(u).mate!==t)throw Error("mate");
   pair.get(t).perm[i]=j;pair.get(u).perm[j]=i;
 }
 if(pair.size!==terms.size)throw Error("missing mate");
 const effective=new Map();
 for(const [key,t] of terms)if(t.row<12&&(t.row<8||r.s[t.row-8].length===2))
   effective.set(key,{row:t.row,points:t.e.map(x=>x[1]),colors:t.e.map(x=>x[0]),flip:0,slot:t.j});
 const longs=F===1?["12:0"]:["L0","L1"];
 for(let f=0;f<F;f++){
   const key=longs[f],long=terms.get(key),pm=pair.get(key),whole=terms.get(pm.mate);
   if(!whole||whole.row<8||whole.row>=12||r.s[whole.row-8].length!==1)throw Error("long mate");
   const translate=new Map(long.e.map((x,i)=>[x[1],whole.e[pm.perm[i]][1]]));
   for(const t of F===1?["12:1","12:2"]:["a"+f,"b"+f]){
     const ee=terms.get(t).e,outer=ee.findIndex(x=>translate.has(x[1]));
     if(outer<0)throw Error("outer");
     const end=translate.get(ee[outer][1]),side=whole.e.findIndex(x=>x[1]===end);
     if(side<0)throw Error("side");
     const points=ee.map(x=>translate.get(x[1])??"v"+(whole.row-8));
     const colors=ee.map(x=>x[0]);const flip=outer===side?0:1;
     if(flip){points.reverse();colors.reverse()}
     effective.set(t,{row:whole.row,points,colors,flip,slot:side});
   }
 }
 if(effective.size!==16)throw Error("virtual size");
 const edges=[];
 for(const [t,x] of effective){
   const p=pair.get(t),y=effective.get(p.mate);
   if(!y)throw Error("unconsumed long");
   if(t>p.mate)continue;
   const swap=p.perm[x.flip]^y.flip;
   for(let i=0;i<2;i++)if(x.colors[i]!==y.colors[i^swap])throw Error("color map");
   edges.push({x,y,swap,t,mate:p.mate});
 }
 if(edges.length!==8)throw Error("edges");
 const pp=edges.filter(e=>e.x.row<8&&e.y.row<8),ps=edges.filter(e=>(e.x.row<8)!==(e.y.row<8)),ss=edges.filter(e=>e.x.row>=8&&e.y.row>=8);
 const pc=pp.flatMap(e=>[e.x.row,e.y.row]).sort((a,b)=>a-b);
 const alternating=pp.length===2&&ps.length===4&&ss.length===2&&pc.every((v,i)=>v===pc[0]+2*i);
 const slots=ps.map(e=>e.x.row>=8?e.x:e.y);
 const rigid=alternating&&new Set(slots.map(x=>x.row)).size===4&&new Set(slots.map(x=>x.slot)).size===1;
 if(!rigid)return {rigid:false};
 const roots=r.p.map((e,i)=>e[0][0][2]>0?i:-1).filter(x=>x>=0);
 const gap=roots.length===3&&roots.map((x,i)=>(roots[(i+1)%3]-x+8)%8).sort((a,b)=>a-b).join(",")==="2,3,3";
 const modes={same:[],finite:[],finite4mod8:[],infinite:[],holSame:[],holFinite:[],holFinite4mod8:[],holInfinite:[]};
 const compose=(a,b)=>[a[0]*b[0],mod(a[0]*b[1]+a[1])],inv=h=>[h[0],mod(-h[0]*h[1])];
 for(const sign of [1,-1])for(let k=0;k<8;k++){
   // Square may be moved by an ACTUAL reversing group element to align frames.
   // Its original CCW indices are retained, so normals have sign*2j+k.
   const angle=t=>t.row<8?t.row:sign*2*(t.row-8)+k;
   const rel=edges.map(e=>{
     const same=(e.x.row<8)===(e.y.row<8),det=(same?-1:sign)*(e.swap?-1:1);
     const gamma=mod(angle(e.y)+(same?4:0)-det*angle(e.x));
     return {...e,h:[det,gamma]};
   });
   const pres=rel.every(e=>e.h[0]===1),fin4=pres&&rel.every(e=>e.h[1]%2===0);
   const inf=rel.filter(e=>e.h[0]===1).every(e=>e.h[1]===0)&&new Set(rel.filter(e=>e.h[0]===-1).map(e=>e.h[1])).size<=1;
   const v=[sign,k];
   if(pres&&sign===1)modes.same.push(v);if(pres)modes.finite.push(v);if(fin4)modes.finite4mod8.push(v);if(inf)modes.infinite.push(v);
   const adj=new Map(),add=(a,b,h)=>{if(!adj.has(a))adj.set(a,[]);adj.get(a).push([b,h])};
   for(const e of rel)for(let i=0;i<2;i++){
     const a=e.x.points[i],b=e.y.points[i^e.swap];add(a,b,e.h);add(b,a,inv(e.h));
   }
   let hol=true;const pot=new Map();
   for(const v of adj.keys())if(!pot.has(v)){
     pot.set(v,[1,0]);const todo=[v];
     for(let j=0;j<todo.length;j++)for(const [w,h] of adj.get(todo[j])){
       const q=compose(h,pot.get(todo[j]));
       if(!pot.has(w)){pot.set(w,q);todo.push(w)}
       else if(pot.get(w)[0]!==q[0]||pot.get(w)[1]!==q[1])hol=false;
     }
   }
   if(hol){if(pres&&sign===1)modes.holSame.push(v);if(pres)modes.holFinite.push(v);if(fin4)modes.holFinite4mod8.push(v);if(inf)modes.holInfinite.push(v)}
 }
 return {rigid,gap,roots,pc,edges,modes};
}
function profile(r){return r.rec.some(x=>x[0][6])?1:r.rec.every(x=>x[0][0])?4:r.rec.some(x=>x[0][5]&&x[1][6])?2:3}
function summarize(all){
 const counts={},survivors=[];
 for(const {F,index,r} of all){
   const p=profile(r),key=F+":"+p,c=counts[key]??(counts[key]={all:0,rigid:0,gap:0,same:0,finite:0,finite4mod8:0,infinite:0,holSame:0,holFinite:0,holFinite4mod8:0,holInfinite:0,gapHolInfinite:0});
   c.all++;const z=analyze(r,F);if(!z.rigid)continue;c.rigid++;if(z.gap)c.gap++;
   for(const [m,v] of Object.entries(z.modes))if(v.length)c[m]++;
   if(z.gap&&z.modes.holInfinite.length)c.gapHolInfinite++;
   if(z.gap&&(z.modes.holInfinite.length||z.modes.holFinite.length||z.modes.holSame.length))survivors.push({F,index,profile:p,align:z.modes});
 }
 return {counts,survivors};
}
if(typeof module!=="undefined"&&module.exports)module.exports={analyze,profile,summarize};
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),crypto=require("node:crypto"),all=[];
 for(let F=1;F<=2;F++){
  let index=0;for(const line of fs.readFileSync(process.argv[F+1],"utf8").split(/\r?\n/).filter(Boolean)){
    const {candidate:r}=JSON.parse(line);if(r)all.push({F,index:++index,r});
  }
  if(index!==(F===1?120:480))throw Error("B10 census count mismatch");
 }
 const {counts,survivors}=summarize(all);
 console.log(JSON.stringify({counts,survivorCount:survivors.length}));
 for(const x of survivors){
  const r=all.find(y=>y.F===x.F&&y.index===x.index).r;
  console.log(JSON.stringify({...x,sha256:crypto.createHash("sha256").update(JSON.stringify(r)).digest("hex")}));
 }
}
