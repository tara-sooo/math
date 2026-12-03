// B11: exact interval local ray geometry on all marked corner trees.
function metric(r,F,a){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const sum=x=>x.reduce((a,b)=>a+b,0),mod=x=>(x%8+8)%8;
 const K=1000000000000n, lo=(x)=>[x,x],num=x=>lo(BigInt(x)*K),add=(x,y)=>[x[0]+y[0],x[1]+y[1]],neg=x=>[-x[1],-x[0]],sub=(x,y)=>add(x,neg(y));
 const floor=(x,y)=>x>=0n?x/y:-((-x+y-1n)/y),ceil=(x,y)=>-floor(-x,y);
 const mul=(x,y)=>{const p=x.flatMap(u=>y.map(v=>u*v)).sort((a,b)=>a<b?-1:a>b?1:0);return [floor(p[0],K),ceil(p[3],K)]};
 const half=x=>[floor(x[0],2n),ceil(x[1],2n)];
 const b=[455089860562n,455089860563n],h=[1414213562373n,1414213562374n];
 // Independently certify interval endpoints from 4b^4+4b^2=1, h^2=2.
 const poly=x=>4n*x**4n+4n*x*x*K*K-K**4n;
 assert(poly(b[0])<0n&&poly(b[1])>0n&&h[0]**2n<2n*K*K&&h[1]**2n>2n*K*K,"interval bounds");
 const L={b,c:sub(num(1),b),"1":num(1)},z=num(0),one=num(1),q=half(h);
 const cos=[one,q,z,neg(q),neg(one),neg(q),z,q],dir=i=>[cos[mod(i)],cos[mod(i-2)]];
 const vadd=(p,q)=>p.map((x,i)=>add(x,q[i])),vsub=(p,q)=>p.map((x,i)=>sub(x,q[i])),scale=(p,t)=>p.map(x=>mul(x,t)),dot=(p,q)=>add(mul(p[0],q[0]),mul(p[1],q[1])),cross=(p,q)=>sub(mul(p[0],q[1]),mul(p[1],q[0]));
 const gt=(x,y)=>x[0]>y[1],dist=(p,q)=>{const t=vsub(p,q);return dot(t,t)};
 const T=new Map();
 for(const [pl,rows,offset] of [[0,r.p,0],[1,r.s,8]])rows.forEach((row,i)=>row.forEach((e,j)=>T.set((i+offset)+":"+j,{e,pl,row:i})));
 const flatList=[];
 if(F===1){const pl=r.rec.some(x=>x[0][6])?0:1;flatList.push({id:"flat:f",pl,c:r.rec.findIndex(x=>x[pl][6])});r.vs.forEach((e,i)=>T.set("12:"+i,{e,pl,kind:i===0?"long":"short"}))}
 else{r.flats.forEach((x,i)=>flatList.push({id:"f"+i,...x}));r.variant.ts.forEach(t=>T.set(t[4],{e:t[3],pl:r.flats[+t[4].slice(-1)].pl,kind:t[4][0]==="L"?"long":"short"}))}
 const nodes=new Map();
 for(const [id,t] of T)if(!t.kind)for(const v of t.e)nodes.set(v[1],v);
 const marks=new Map();
 for(const [id,t] of T)if(t.kind==="long")for(const v of t.e)marks.set(v[1],{c:v[0],pl:t.pl});
 const results=[],witnesses=[];
 function* perms(x){if(!x.length){yield [];return}for(const v of new Set(x)){const y=x.slice();y.splice(y.indexOf(v),1);for(const t of perms(y))yield [v,...t]}}
 function* product(xs,i=0,p=[]){if(i===xs.length){yield p;return}for(const x of xs[i])yield* product(xs,i+1,[...p,x])}
 function checkCircle(pts,D2){
  for(let i=0;i<pts.length;i++)for(let j=0;j<i;j++)if(gt(dist(pts[i],pts[j]),D2))return false;
  for(let i=0;i<pts.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
   const u=vsub(pts[j],pts[i]),v=vsub(pts[k],pts[i]),w=vsub(pts[k],pts[j]);
   // Strictly acute certifies circumcenter inside triangle. For uncertain
   // right/obtuse cases skip circumradius test (safe relaxation).
   if(!gt(dot(u,v),z)||!gt(dot(scale(u,num(-1)),w),z)||!gt(dot(v,w),z))continue;
   const A=dot(u,u),B=dot(v,v),C=dot(w,w),c=cross(u,v);
   if(gt(mul(mul(A,B),C),mul(D2,mul(c,c))))return false;
  }
  return true
 }
 function knownPoint(id){
  if(id.startsWith("8c")){
   const i=+id.slice(2),A=half(mul(add(one,h),b));
   return {p:vadd(scale(dir(i),A),scale(dir(i+2),neg(half(b)))),A,steps:1,count:8}
  }
  if(id.startsWith("4c")){
   const i=+id.slice(2);return {p:vadd(scale(dir(2*i),half(one)),scale(dir(2*i+2),neg(half(one)))),A:half(one),steps:2,count:4}
  }
  if(id.startsWith("4r")){
   const i=r.s.findIndex(row=>row.some(e=>e.some(v=>v[1]===id)));assert(i>=0,"root row");
   const x=L[a.lengths[(i+8)+":0"]];return {p:vadd(scale(dir(2*i),half(one)),scale(dir(2*i+2),sub(x,half(one)))),A:half(one),steps:2,count:4}
  }
  return null
 }
 for(let c=0;c<4;c++){
  const n=[];
  for(const v of nodes.values())if(v[0]===c){const sg=v[1][0]==="8"?1:-1,rr=v[2],hh=sg===1?1:2;n.push({id:v[1],d:rr+1,w:sg*(4*rr+(v[1].includes("c")?hh:0)),sg,neg:0,boundary:true})}
  for(let j=0;j<2;j++)for(let k=4;k<7;k++)for(let i=0;i<r.rec[c][j][k];i++){
   const sg=j===0?1:-1;const ff=k===6?flatList.find(x=>x.c===c&&x.pl===j):null;
   n.push({id:ff?ff.id:"i"+c+"_"+j+"_"+k+"_"+i,d:k===6?2:3,w:sg*4,sg,neg:+(k===5),flat:!!ff})
  }
  assert(sum(n.map(x=>x.d-2))===-2&&sum(n.map(x=>x.w))===0,"inventory");
  const mark=[...marks].filter(([_,v])=>v.c===c).map(([id])=>id);
  assert(mark.length<=1,"A48 marks");
  const demands=r.ds.filter(d=>d[0]===c),seq=n.flatMap((v,i)=>Array(v.d-1).fill(i));
  const stat={c,trees:0,route:0,local:0,metric:0,failCircle:0,failSector:0,failBoundary:0};
  let best=null;
  for(const order of perms(seq)){
   const d=n.map(v=>v.d),edges=[];
   for(const i of order){const j=d.indexOf(1);edges.push([i,j]);d[i]--;d[j]=0}
   edges.push(d.flatMap((x,i)=>x===1?[i]:[]));assert(edges.at(-1).length===2,"tree leaves");stat.trees++;
   const positions=mark.map(m=>[...n.flatMap((v,i)=>v.sg===(marks.get(m).pl===0?1:-1)&&v.id!==flatList.find(x=>x.pl===marks.get(m).pl&&x.id===m)?.id?[[0,i]]:[]),...edges.map((_,i)=>[1,i])]);
   for(const pos of product(positions)){
    const ns=n.map(x=>({...x})),id=new Map(ns.map((v,i)=>[v.id,i])),es=[];
    pos.forEach(([typ,i],j)=>{if(typ===0)id.set(mark[j],i);else{id.set(mark[j],ns.length);ns.push({id:mark[j],d:2,w:0,sg:marks.get(mark[j]).pl===0?1:-1,neg:1})}});
    edges.forEach(([i,j],k)=>{const mid=pos.flatMap(([typ,l],m)=>typ===1&&l===k?[id.get(mark[m])]:[]),z=[i,...mid,j];for(let l=1;l<z.length;l++)es.push([z[l-1],z[l]])});
    const g=Array.from({length:ns.length},()=>[]);es.forEach(([i,j],l)=>{g[i].push([j,l]);g[j].push([i,l])});
    const ang=ns.map(()=>new Map());let ok=true;
    function flow(i,p){
     let z=ns[i].w;
     for(const [j,h] of g[i])if(j!==p){const q=flow(j,i);z+=q;ang[i].set(h,4+ns[i].sg*q);ang[j].set(h,4-ns[j].sg*q);if(!q||Math.abs(q)>=4)ok=false}
     return z
    }
    if(flow(0,-1)!==0||!ok||ns.some((v,i)=>[...ang[i].values()].filter(x=>x>4).length!==v.neg))continue;
    const ports=ns.map(()=>[]),use=Array(es.length).fill(0);
    for(let di=0;di<demands.length;di++){
     const [,a0,b0,ta,ra,tb,rb]=demands[di],u=id.get(a0),v=id.get(b0);
     assert(u!==undefined&&v!==undefined,"missing mark");
     if(u===v){ok=false;break}
     const len=a.lengths[ta];assert(len===a.lengths[tb]&&L[len],"length");
     const par=new Map([[u,[-1,-1]]]),stack=[u];
     while(stack.length&&!par.has(v)){const i=stack.pop();for(const [j,h] of g[i])if(!par.has(j)){par.set(j,[i,h]);stack.push(j)}}
     let i=v;while(i!==u){const [j,h]=par.get(i);if(++use[h]>2){ok=false;break}
      ports[i].push({h,di,tag:i===v?b0:null,term:i===v?tb:null,role:i===v?rb:null,len});
      ports[j].push({h,di,tag:j===u?a0:null,term:j===u?ta:null,role:j===u?ra:null,len});i=j
     }if(!ok)break
    }
    if(!ok||use.some(x=>x!==2))continue;stat.route++;
    const vertexCert=[];
    for(let v=0;v<ns.length&&ok;v++){
     const ps=ports[v],sectors=g[v].map(x=>x[1]),by=sectors.map(h=>ps.flatMap((p,j)=>p.h===h?[j]:[]));
     assert(by.every(x=>x.length===2),"port count");
     const local=[],transit=new Map();
     ps.forEach((p,j)=>{if(p.tag===null){if(!transit.has(p.di))transit.set(p.di,[]);transit.get(p.di).push(j)}});
     for(const a of transit.values()){if(a.length!==2||ps[a[0]].h===ps[a[1]].h){ok=false;break}local.push(a)}
     for(const m of mark)if(id.get(m)===v){const a=ps.flatMap((p,j)=>p.tag===m?[j]:[]);if(a.length!==2||ps[a[0]].h===ps[a[1]].h){ok=false;break}local.push(a)}
     if(!ok)break;
     const reach=new Set([sectors[0]]);let changed=true;while(changed){changed=false;for(const [i,j] of local){const x=ps[i].h,y=ps[j].h;if(reach.has(x)!==reach.has(y)){reach.add(x);reach.add(y);changed=true}}}
     if(reach.size!==sectors.length||ps.length-2*local.length!==(ns[v].boundary||ns[v].flat?2:0)){ok=false;break}
     const xor=[...by,...local],kp=knownPoint(ns[v].id);let valid=null;
     for(let bits=0;bits<2**ps.length;bits++){
      const role=i=>(bits>>i)&1;
      if(ps.some((p,j)=>p.role!==null&&role(j)!==p.role)||!xor.every(([i,j])=>role(i)!==role(j)))continue;
      // Relative ray angles, quarter-turn index. Each sector's outgoing
      // ray to its backward incoming ray is CCW by its true angle.
      const constraints=by.map(([i,j])=>role(i)===0?[i,j,ang[v].get(ps[i].h)]:[j,i,ang[v].get(ps[i].h)]).concat(local.map(([i,j])=>[i,j,0]));
      const theta=Array(ps.length).fill(null);theta[0]=0;let change=true,bad=false;
      while(change){change=false;for(const [i,j,d] of constraints){
       if(theta[i]!==null&&theta[j]===null){theta[j]=mod(theta[i]+d);change=true}
       else if(theta[j]!==null&&theta[i]===null){theta[i]=mod(theta[j]-d);change=true}
       else if(theta[i]!==null&&theta[j]!==null&&mod(theta[j]-theta[i])!==mod(d))bad=true
      }}
      if(bad||theta.some(x=>x===null))continue;
      stat.local++;
      // At known boundary points fix actual direction by the exterior
      // terminal flags, retaining all consistent orientations.
      let offset=0,offKnown=false;
      if(kp){for(let i=0;i<ps.length;i++){
       const t=T.get(ps[i].term);if(!t||t.kind)continue;
       // T row is CCW exterior. At role 0 ray points forward, role 1 backward.
       const expected=mod((t.pl===0?t.row:2*t.row)+2+4*role(i));
       const d=mod(expected-theta[i]);if(offKnown&&offset!==d)bad=true;else{offset=d;offKnown=true}
      }if(bad||!offKnown)continue}
      const rays=theta.map((x,i)=>scale(dir(x+offset),L[ps[i].len]));
      const all=[[z,z],...rays];
      const D2=ns[v].sg===1?h:num(2);
      // Whole target circumdisk, and each individual sector's piece
      // lies in a copy of the source circumdisk (and of the square).
      if(!checkCircle(all,D2)){stat.failCircle++;continue}
      if(by.some(([i,j])=>!checkCircle([[z,z],rays[i],rays[j]],h))){stat.failSector++;continue}
      if(kp){let fail=false;for(const ray of rays){const tip=vadd(kp.p,ray);for(let j=0;j<kp.count;j++)if(gt(dot(dir(j*kp.steps),tip),kp.A))fail=true}if(fail){stat.failBoundary++;continue}}
      valid={point:ns[v].id,angles:[...ang[v]],ports:ps.map((p,i)=>[p.term,p.tag,p.len,role(i),mod(theta[i]+offset)])};break
     }
     if(!valid){ok=false;break}vertexCert.push(valid)
    }
    if(ok){stat.metric++;if(!best)best={nodes:ns.map(x=>x.id),edges:es,marks:mark.map(m=>[m,ns[id.get(m)].id]),vertexCert}}
   }
  }
  results.push(stat);witnesses.push(best)
 }
 return {pass:results.every(x=>x.metric>0),results,witnesses}
}
module.exports={metric};
