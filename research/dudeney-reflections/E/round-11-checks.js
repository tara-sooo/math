function run(){
 let seed=0x5e1100;
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const ck=(p,msg)=>{if(!p)throw Error(msg)};
 const point=(x,y)=>`${x},${y}`;
 function mesh(m){
  const V=new Map(), edges=[];
  const id=(x,y)=>{let k=point(x,y);if(!V.has(k))V.set(k,{x,y,d:0,cv:0});return V.get(k)};
  function edge(x,y,dx,dy){
   const q=[0,...[1,2].filter(()=>rnd(2)),3];
   for(let i=1;i<q.length;i++){let a=id(x+dx*q[i-1],y+dy*q[i-1]),b=id(x+dx*q[i],y+dy*q[i]);a.d++;b.d++;edges.push([a,b])}
  }
  for(let x=0;x<=m;x++)for(let y=0;y<=m;y++){
   if(x<m)edge(3*x,3*y,1,0);
   if(y<m)edge(3*x,3*y,0,1)
  }
  for(let x=0;x<m;x++)for(let y=0;y<m;y++)for(const [u,v] of [[0,0],[1,0],[1,1],[0,1]])id(3*(x+u),3*(y+v)).cv++;
  for(const v of V.values()){
   const bx=v.x===0||v.x===3*m,by=v.y===0||v.y===3*m;
   const b=bx||by,t=+(bx&&by),r=v.d-2;
   Object.assign(v,{t,r,b: +(b&&!t&&r>0),c:+(!b&&v.d>=3),f:0,split:+(t&&r>0),rf:0});
   ck(v.cv===v.rf+v.t+v.r+v.b+2*v.c+v.f,"local CC");
   if(!v.cv)ck(["t","r","b","c","f","split","rf"].every(k=>v[k]===0),"zero row");
   else ck(v.cv+v.t+v.b+v.f===v.r+2&& (v.t||v.cv>=2),"true degree")
  }
  ck(edges.length+1===V.size+m*m,"mesh Euler");
  ck([...V.values()].reduce((a,v)=>a+v.d,0)===2*edges.length,"handshake");
  return {V,edges};
 }
 const totals={trials:0,materialOccurrences:0,components:0,straightMarks:0,cornerFree:0,permutedLabels:0,reflections:0,checks:"all passed"};
 const corners=[[0,0],[1,0],[1,1],[0,1]];
 for(let m=2;m<=5;m++)for(let t=0;t<128;t++){
  const P=mesh(m),S=mesh(m),perm=Array.from({length:m*m},(_,i)=>i);
  for(let i=perm.length-1;i>0;i--){const j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]]}
  const g=new Map(),all=[];
  for(const [tag,M] of [["P",P],["S",S]])for(const v of M.V.values())if(v.cv){v.key=tag+point(v.x,v.y);g.set(v.key,[]);all.push(v)}
  const occ=[];
  for(let i=0;i<m*m;i++){
   const x=i%m,y=Math.floor(i/m),j=perm[i],X=j%m,Y=Math.floor(j/m),sym=rnd(8);
   totals.permutedLabels+=+(i!==j);totals.reflections+=+(sym>=4);
   for(const [u,v] of corners){
    let a=u,b=v;if(sym>=4)a=1-a;
    for(let j=0;j<sym%4;j++)[a,b]=[1-b,a];
    const p=P.V.get(point(3*(x+u),3*(y+v))),s=S.V.get(point(3*(X+a),3*(Y+b)));
    ck(p.cv>0&&s.cv>0,"intrinsic corner");
    g.get(p.key).push(s);g.get(s.key).push(p);occ.push([p,s])
   }
  }
  const C=[];
  for(const v of all)if(v.comp===undefined){
   const c=C.length,A=[],todo=[v];v.comp=c;
   for(let h=0;h<todo.length;h++){const z=todo[h];A.push(z);for(const q of g.get(z.key))if(q.comp===undefined){q.comp=c;todo.push(q)}}
   C.push(A)
  }
  for(const [a,b] of occ)ck(a.comp===b.comp,"component matching");
  const fields=["t","r","b","c","f","split","cv","rf"];
  const sum=(vs,k)=>vs.reduce((a,v)=>a+v[k],0);
  for(const [i,A] of C.entries()){
   const p=A.filter(v=>v.key[0]==="P"),s=A.filter(v=>v.key[0]==="S");
   const e=occ.filter(([v])=>v.comp===i).length,beta=e+1-A.length;
   ck(beta>=0,"rank");
   ck(4*sum(p,"t")+8*sum(p,"r")===8*sum(s,"r")+4*sum(s,"t"),"component angle");
   ck(2*beta+sum(p,"t")+sum(s,"t")+sum(p,"b")+sum(s,"b")+sum(p,"f")+sum(s,"f")===sum(p,"r")+sum(s,"r")+2,"component Euler");
   ck(sum(p,"t")+sum(s,"t")+beta>=1,"component weight");
   totals.cornerFree+=+(sum(p,"t")+sum(s,"t")===0);
  }
  for(const M of [P,S]){
   const defaultLabel=rnd(C.length);
   const vs=[...M.V.values()];
   for(const v of vs)if(!v.cv){v.comp=defaultLabel;totals.straightMarks++}
   for(let i=0;i<C.length;i++)for(const k of fields)ck(sum(vs.filter(v=>v.comp===i),k)===sum(vs.filter(v=>v.comp===i&&v.cv),k),"zero-row component sums");
   ck(sum(vs,"t")===4&&sum(vs,"r")===2*(m*m-1),"global resources");
  }
  totals.trials++;totals.materialOccurrences+=occ.length;totals.components+=C.length;
 }
 return totals;
}
console.log(JSON.stringify(run(),null,2));
