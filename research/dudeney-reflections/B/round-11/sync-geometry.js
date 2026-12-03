// B11: exact forced synchronization of marked endpoint positions.
function syncGeometry(r,F,a,certs,S){
 const assert=(x,m)=>{if(!x)throw Error(m)},mod=x=>(x%8+8)%8;
 // Exact homogeneous row reduction. Query whether prefix difference
 // belongs to row space, with no bounds on positive integer word lengths.
 const N=S.cols.length,M=S.R.length;
 const mat=Array.from({length:M},()=>Array(N).fill(0n));
 S.cols.forEach((col,j)=>col.forEach(([i,s])=>mat[i][j]+=BigInt(s)));
 const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){const c=a%b;a=b;b=c}return a};
 function norm(a){const g=a.reduce(gcd,0n);return g?a.map(x=>x/g):a}
 const piv=[];let row=0;
 for(let j=0;j<N;j++){
  const i=mat.findIndex((r,i)=>i>=row&&r[j]!==0n);if(i<0)continue;
  [mat[i],mat[row]]=[mat[row],mat[i]];
  const x=mat[row][j];for(let k=row+1;k<M;k++)if(mat[k][j]){
   const y=mat[k][j],g=gcd(x,y);mat[k]=norm(mat[k].map((v,h)=>v*(x/g)-mat[row][h]*(y/g)))
  }
  piv.push(j);row++
 }
 function zero(a){a=a.slice();for(let i=0;i<piv.length;i++){const j=piv[i];if(a[j]){const x=mat[i][j],y=a[j],g=gcd(x,y);a=norm(a.map((v,k)=>v*(x/g)-mat[i][k]*(y/g)))}}return a.every(x=>x===0n)}
 const K=1000000000000n,lo=x=>[x,x],num=x=>lo(BigInt(x)*K),add=(x,y)=>[x[0]+y[0],x[1]+y[1]],neg=x=>[-x[1],-x[0]],sub=(x,y)=>add(x,neg(y));
 const floor=(x,y)=>x>=0n?x/y:-((-x+y-1n)/y),ceil=(x,y)=>-floor(-x,y);
 const mul=(x,y)=>{const p=x.flatMap(u=>y.map(v=>u*v)).sort((a,b)=>a<b?-1:a>b?1:0);return [floor(p[0],K),ceil(p[3],K)]};
 const half=x=>[floor(x[0],2n),ceil(x[1],2n)];
 const b=[455089860562n,455089860563n],h=[1414213562373n,1414213562374n],one=num(1),z=num(0),q=half(h);
 const poly=x=>4n*x**4n+4n*x*x*K*K-K**4n;
 assert(poly(b[0])<0n&&poly(b[1])>0n&&h[0]**2n<2n*K*K&&h[1]**2n>2n*K*K,"bounds");
 const L={b,c:sub(one,b),"1":one},cos=[one,q,z,neg(q),neg(one),neg(q),z,q],dir=i=>[cos[mod(i)],cos[mod(i-2)]];
 const vadd=(p,q)=>p.map((x,i)=>add(x,q[i])),vsub=(p,q)=>p.map((x,i)=>sub(x,q[i])),scale=(p,t)=>p.map(x=>mul(x,t)),dot=(p,q)=>add(mul(p[0],q[0]),mul(p[1],q[1])),cross=(p,q)=>sub(mul(p[0],q[1]),mul(p[1],q[0]));
 const gt=(x,y)=>x[0]>y[1],disjoint=(x,y)=>gt(x,y)||gt(y,x),vd=(x,y)=>x.some((v,i)=>disjoint(v,y[i]));
 const T=new Map();for(const [pl,rows,offset] of [[0,r.p,0],[1,r.s,8]])rows.forEach((row,i)=>row.forEach((e,j)=>T.set((i+offset)+":"+j,{e,pl,row:i})));
 const flats=[];
 if(F===1){const pl=r.rec.some(x=>x[0][6])?0:1;flats.push({id:"flat:f",pl});r.vs.forEach((e,i)=>T.set("12:"+i,{e,pl,kind:i===0?"long":"short",group:0}))}
 else{r.flats.forEach((x,i)=>flats.push({id:"f"+i,...x}));r.variant.ts.forEach(t=>{const g=+t[4].slice(-1);T.set(t[4],{e:t[3],pl:r.flats[g].pl,kind:t[4][0]==="L"?"long":"short",group:g})})}
 function kp(id){
  if(id.startsWith("8c")){const i=+id.slice(2),A=half(mul(add(one,h),b));return vadd(scale(dir(i),A),scale(dir(i+2),neg(half(b))))}
  if(id.startsWith("4c")){const i=+id.slice(2);return vadd(scale(dir(2*i),half(one)),scale(dir(2*i+2),neg(half(one))))}
  if(id.startsWith("4r")){const i=r.s.findIndex(row=>row.some(e=>e.some(v=>v[1]===id)));assert(i>=0,"root row");return vadd(scale(dir(2*i),half(one)),scale(dir(2*i+2),sub(L[a.lengths[(i+8)+":0"]],half(one))))}
  return null
 }
 const nodes=[],ids=new Map(),alias=new Map();
 certs.forEach((cert,c)=>cert.nodes.forEach((id,i)=>{
  let pl;
  if(/^[48][cr]/.test(id))pl=id[0]==="8"?0:1;
  else if(id[0]==="i")pl=+id.split("_")[1];
  else if(flats.some(f=>f.id===id))pl=flats.find(f=>f.id===id).pl;
  else{const l=[...T.values()].find(t=>t.kind==="long"&&t.e.some(v=>v[1]===id));assert(l,"mark placement");pl=l.pl}
  const n=nodes.length;ids.set(c+":"+i,n);alias.set(id,n);nodes.push({c,i,id,pl,point:kp(id),ports:cert.vertexCert[i].ports,adj:[]})
 }));
 certs.forEach((cert,c)=>cert.marks.forEach(([m,id])=>alias.set(m,alias.get(id))));
 const links=[];
 function link(u,v,ta,tb,len,why){
  assert(u!==undefined&&v!==undefined,"node");
  if(nodes[u].pl!==nodes[v].pl)throw Error("synchronous placement parity");
  if(u===v)return false;
  nodes[u].adj.push({v,ta,tb,len});nodes[v].adj.push({v:u,ta:tb,tb:ta,len});links.push({u:nodes[u].id,v:nodes[v].id,ta,tb,len,why});return true
 }
 let forced=0;
 for(const [j,paths] of S.R.entries()){
  const P=paths.map(p=>{const a=Array(N).fill(0n),r=[a.slice()];for(const [h] of p.path){a[h]++;r.push(a.slice())}return r});
  for(let i=0;i<P[0].length;i++)for(let k=0;k<P[1].length;k++){
   if(!zero(P[0][i].map((v,h)=>v-P[1][k][h])))continue;
   const u=ids.get(paths[0].c+":"+paths[0].pts[i]),v=ids.get(paths[1].c+":"+paths[1].pts[k]);
   const p=nodes[u].ports.filter(p=>p[6]===paths[0].di),q=nodes[v].ports.filter(p=>p[6]===paths[1].di);
   assert(p.length&&q.length&&p.every(x=>x[4]===p[0][4]&&x[2]===p[0][2])&&q.every(x=>x[4]===q[0][4]&&x[2]===q[0][2])&&p[0][2]===q[0][2],"sync port");
   if(i>0&&i<P[0].length-1&&k>0&&k<P[1].length-1)forced++;
   if(!link(u,v,p[0][4],q[0][4],p[0][2],["sync",j,i,k]))return {pass:false,reason:"sync-self",links,forced}
  }
 }
 for(const [id,t] of T)if(t.kind==="short"){
  const [x,y]=t.e.map(v=>alias.get(v[1]));assert(x!==undefined&&y!==undefined,"short node");
  const px=nodes[x].ports.find(p=>p[0]===id),py=nodes[y].ports.find(p=>p[0]===id);
  assert(px&&py&&px[2]===py[2],"short ports");
  if(!link(x,y,px[4],py[4],px[2],["partial-short",id]))return {pass:false,reason:"short-self",links,forced}
 }
 const coords=nodes.map(()=>null),rot=nodes.map(()=>null),components=[];
 const order=nodes.map((_,i)=>i).sort((i,j)=>+(nodes[j].point!==null)-+(nodes[i].point!==null));
 const pt=(p)=>p.map(v=>v.map(String));
 for(const i of order)if(coords[i]===null){
  const anchor=nodes[i].point!==null;coords[i]=nodes[i].point??[z,z];rot[i]=0;const stack=[i],C=[i];
  while(stack.length){
   const u=stack.pop();for(const e of nodes[u].adj){
    const v=e.v,R=mod(rot[u]+e.ta-e.tb+4),P=vadd(coords[u],scale(dir(rot[u]+e.ta),L[e.len]));
    if(coords[v]!==null){if(rot[v]!==R)return {pass:false,reason:"cycle-rotation",links,forced,conflict:[nodes[u].id,nodes[v].id,rot[v],R]};if(vd(coords[v],P))return {pass:false,reason:"cycle-position",links,forced,conflict:[nodes[u].id,nodes[v].id,pt(coords[v]),pt(P)]};continue}
    if(nodes[v].point&&(R!==0||vd(nodes[v].point,P)))return {pass:false,reason:"fixed-position",links,forced,conflict:[nodes[u].id,nodes[v].id,pt(nodes[v].point),pt(P),R]};
    coords[v]=P;rot[v]=R;stack.push(v);C.push(v)
   }
  }
  const pts=C.flatMap(u=>[coords[u],...nodes[u].ports.map(p=>vadd(coords[u],scale(dir(rot[u]+p[4]),L[p[2]])))]);
  const D2=nodes[i].pl===0?h:num(2);
  if(anchor){
   const A=nodes[i].pl===0?half(mul(add(one,h),b)):half(one),step=nodes[i].pl===0?1:2;
   for(const p of pts)for(let j=0;j<8;j+=step)if(gt(dot(dir(j),p),A))return {pass:false,reason:"target-halfplane",links,forced,conflict:[nodes[i].id,pt(p),j]}
  }
  for(let u=0;u<pts.length;u++)for(let v=0;v<u;v++){const d=vsub(pts[u],pts[v]);if(gt(dot(d,d),D2))return {pass:false,reason:"component-diameter",links,forced,conflict:[nodes[i].id,pt(pts[u]),pt(pts[v])]}}
  components.push({anchor,nodes:C.map(u=>({id:nodes[u].id,rot:rot[u],pos:pt(coords[u])}))});
 }
 return {pass:true,links,forced,components}
}
module.exports={syncGeometry};
