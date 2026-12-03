// B11: analyze B10 signed terminal records; exact virtual normal and slot checks.
function analyze(r,F){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const T=new Map(),mate=new Map(),ends=new Map();
 for(const [pl,rows,offset] of [[0,r.p,0],[1,r.s,8]])rows.forEach((row,i)=>row.forEach((e,j)=>T.set((i+offset)+":"+j,{id:(i+offset)+":"+j,e,pl,row:i,kind:"outer"})));
 if(F===1){const pl=r.rec.some(x=>x[0][6])?0:1;r.vs.forEach((e,i)=>T.set("12:"+i,{id:"12:"+i,e,pl,kind:i===0?"long":"short",group:0}))}
 else {assert(r.variant.kind==="separate-long","F2 kind");r.variant.ts.forEach(t=>{let id=t[4],group=+id.slice(-1);T.set(id,{id,e:t[3],pl:r.flats[group].pl,kind:id[0]==="L"?"long":"short",group})})}
 for(const [c,a,b,x,i,y,j] of r.ds){assert(T.get(x).e[i][1]===a&&T.get(y).e[j][1]===b,"endpoint");assert(T.get(x).e[i][0]===c&&T.get(y).e[j][0]===c,"color");assert(!ends.has(x+":"+i)&&!ends.has(y+":"+j),"duplicate");ends.set(x+":"+i,[y,j]);ends.set(y+":"+j,[x,i]);if(mate.has(x))assert(mate.get(x)===y,"mate");mate.set(x,y);mate.set(y,x)}
 assert(ends.size===2*T.size,"terminal coverage");
 const pairs=[...T.keys()].filter(x=>x<mate.get(x)).map(x=>[x,mate.get(x)]);
 const P=x=>T.get(x).kind==="outer"&&T.get(x).pl===0;
 const pp=r.p.map((_,i)=>P(mate.get(i+":0")));
 const roots=r.p.flat().map(e=>e[0]).filter(x=>x[2]>0).map(x=>+x[1].slice(2));
 const stages={};
 stages.A46=roots.length===3&&roots.map((v,i)=>(roots[(i+1)%3]-v+8)%8).sort((a,b)=>a-b).join()==="2,3,3";
 const slots=[],eff=new Map(),lengths={};
 for(let i=0;i<8;i++){const id=i+":0";eff.set(id,{pl:0,row:i,order:[0,1]});lengths[id]="b"}
 for(let i=0;i<4;i++){
  const ids=r.s[i].map((_,j)=>(i+8)+":"+j);
  if(ids.length===2){slots.push(ids);for(const id of ids)eff.set(id,{pl:1,row:i,order:[0,1]})}
  else{
   const w=ids[0],l=mate.get(w),L=T.get(l);assert(L.kind==="long","whole long");
   const shorts=[...T.values()].filter(t=>t.kind==="short"&&t.group===L.group);
   assert(shorts.length===2,"short pair");const si=[];
   for(let j=0;j<2;j++){
    const [ll,li]=ends.get(w+":"+j);assert(ll===l,"whole endpoint");
    const v=L.e[li],t=shorts.find(t=>t.e.some(u=>u[1]===v[1]));
    assert(t,"short endpoint");const k=t.e.findIndex(u=>u[1]===v[1]);
    const order=j===0?[k,1-k]:[1-k,k];eff.set(t.id,{pl:1,row:i,order});si.push(t.id)
   }
   assert(si[0]!==si[1],"distinct shorts");slots.push(si);lengths[w]=lengths[l]="1"
  }
 }
 stages.D59=pp.filter(Boolean).length===4&&pp.every((v,i)=>v!==pp[(i+1)%8])&&slots.every(row=>row.filter(x=>P(mate.get(x))).length===1);
 if(!stages.D59)return {stages,roots,pp};
 let low=slots.map(row=>row.findIndex(x=>P(mate.get(x))));
 for(const row of slots)row.forEach(x=>lengths[x]=P(mate.get(x))?"b":"c");
 for(const [x,y] of pairs)assert(lengths[x]===lengths[y],"paired length");
 const Scolors=r.s.map(row=>row[0][0][0]);
 const jmap=new Map(Scolors.map((x,i)=>[x,i]));
 const centers=slots.map((row,i)=>{
  const t=T.get(row[0]),o=eff.get(row[0]).order;return jmap.get(t.e[o[1]][0])
 });
 stages.A49=low.every(x=>x===low[0]);
 let sigma=[];
 if(stages.A49){for(let i=0;i<4;i++)sigma[(i+1-low[0]+4)%4]=centers[i];stages.A49=sigma.every((v,i)=>v!==i&&sigma[v]===i)}
 const raw=pairs.map(([x,y])=>({x,y,det:(T.get(x).pl===T.get(y).pl?-1:1)*(ends.get(x+":0")[1]===0?1:-1)}));
 const ePairs=pairs.filter(([x,y])=>eff.has(x)&&eff.has(y)).map(([x,y])=>{
  const X=eff.get(x),Y=eff.get(y);
  const q=ends.get(x+":"+X.order[0])[1]===Y.order[0]?1:-1;
  return {x,y,X,Y,det:(X.pl===Y.pl?-1:1)*q}
 });
 const mod=x=>(x%8+8)%8;
 // If normal frame is carried through a reversing anchor, square normals
 // acquire reversed order and effective roles reverse simultaneously.
 const motions={sameSign:[],finite4mod8:[],finite8div:[],mixedInfinite:[]};
 for(const sign of [1,-1])for(let k=0;k<8;k++){
  const norm=X=>X.pl===0?X.row:mod(sign*2*X.row+k);
  const words=ePairs.map(({X,Y,det})=>{const d=det*(X.pl!==Y.pl?sign:1),u=norm(X),v=mod(norm(Y)+(X.pl===Y.pl?4:0));return [d,d===1?mod(v-u):mod(v+u)]});
  if(sign===1&&raw.every(x=>x.det===1)&&words.every(x=>x[0]===1))motions.sameSign.push([sign,k]);
  if(words.every(x=>x[0]===1)){motions.finite8div.push([sign,k]);if(words.every(x=>x[1]%2===0))motions.finite4mod8.push([sign,k])}
  if(words.every(x=>x[0]===-1||x[1]===0)&&new Set(words.filter(x=>x[0]===-1).map(x=>x[1])).size<=1)motions.mixedInfinite.push([sign,k]);
 }
 stages.motion=Object.values(motions).some(x=>x.length);
 return {stages,roots,pp,slots,low,centers,sigma,lengths,raw,ePairs,motions}
}
module.exports={analyze};
