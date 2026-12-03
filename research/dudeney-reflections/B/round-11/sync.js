// B11: synchronized full side path counts, no word-length cutoff.
function sync(r,certs,choice,frame,F){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const pairs=new Map(),route=[];
 const key=(a,b)=>a<b?a+"|"+b:b+"|"+a;
 const idpair=(a,b)=>[a,b].sort();
 let offset=0;const ed=[];
 for(let c=0;c<4;c++){
  const cert=certs[c],demands=r.ds.filter(d=>d[0]===c),adj=cert.nodes.map(()=>[]);
  cert.edges.forEach(([u,v],h)=>{adj[u].push([v,h,1]);adj[v].push([u,h,-1]);ed.push({u,v,c,h,id:offset+h})});
  for(let di=0;di<demands.length;di++){
   const [,a,b,x,i,y,j]=demands[di];const pathKey=key(x,y);
   if(!pairs.has(pathKey))pairs.set(pathKey,[]);
   const u=cert.nodes.findIndex((v,k)=>cert.vertexCert[k].ports.some(p=>p[1]===a&&p[6]===di)),v=cert.nodes.findIndex((v,k)=>cert.vertexCert[k].ports.some(p=>p[1]===b&&p[6]===di));assert(u>=0&&v>=0&&u!==v,"path endpoints");
   const par=new Map([[u,null]]),todo=[u];while(todo.length){let p=todo.pop();for(const [q,h,s] of adj[p])if(!par.has(q)){par.set(q,[p,h,s]);todo.push(q)}}
   let z=v,path=[];while(z!==u){const [p,h,s]=par.get(z);path.push([offset+h,s]);z=p}path.reverse();
   let pts=[u];for(const [h,s] of path){const e=ed[h];pts.push(s===1?e.v:e.u)}
   if(x>y){path.reverse();path=path.map(([h,s])=>[h,-s]);pts.reverse()}
   pairs.get(pathKey).push({c,di,path,pts,term:idpair(x,y),roles:x<y?[i,j]:[j,i]})
  }
  offset+=cert.edges.length
 }
 const R=[...pairs.values()];assert(R.every(x=>x.length===2),"paired endpoints");
 const cols=ed.map(()=>[]);R.forEach((r,i)=>r.forEach((x,j)=>x.path.forEach(([h,s])=>cols[h].push([i,j===0?1:-1]))));assert(cols.every(x=>x.length===2),"two flags");
 // A positive circulation on symmetric double cover iff all arcs lie on directed cycles.
 const V=2*R.length,g=Array.from({length:V},()=>[]);
 const ix=(i,s)=>2*i+(s===1?0:1);
 for(const [[i,s],[j,t]] of cols){g[ix(i,-s)].push(ix(j,t));g[ix(j,-t)].push(ix(i,s))}
 const reach=g.map((_,i)=>{const seen=new Set([i]),todo=[i];while(todo.length){const u=todo.pop();for(const v of g[u])if(!seen.has(v)){seen.add(v);todo.push(v)}}return seen});
 for(let i=0;i<V;i++)for(const j of g[i])if(!reach[j].has(i))return {pass:false,reason:"positive-count",cut:[...reach[j]],arc:[i,j],cols,R};
 // Signed parity of reflection-owner occurrences on two traces. Each edge
 // determinant is already the actual required product of determinants.
 const D=ed.map(e=>certs[e.c].path.transport[e.h][3]);
 for(const p of R)if(p[0].path.reduce((a,[h])=>a*D[h],1)!==p[1].path.reduce((a,[h])=>a*D[h],1))return {pass:false,reason:"paired-det",R};
 return {pass:true,cols,R}
}
module.exports={sync};
