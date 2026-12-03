function assert(ok,m){if(!ok)throw Error(m||"assert")}

function allGraphs(rows){
 const M=new Map();let total=0;
 function go(rem,edges){
  if(!rem.length){total++;const e=edges.map(([i,j])=>[Math.min(i,j),Math.max(i,j)]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);const k=e.map(x=>x.join(",")).join(";");let v=M.get(k);if(v)v.count++;else M.set(k,{edges:e,count:1});return;}
  const [i,...rest]=rem;for(let k=0;k<rest.length;k++)go(rest.filter((_,j)=>j!==k),[...edges,[rows[i],rows[rest[k]]]]);
 }
 go(rows.map((_,i)=>i),[]);return{total,graphs:[...M.values()]};
}

function rowTest(edges,b,nB=7){
 const n=b.length;let checks=0;
 for(let i=0;i<nB;i++)if(!edges.some(([u,s,v,t])=>u===i||v===i))return{ok:false,isolated:i,checks};
 for(let code=0;code<3**(n-nB);code++){
  const z=Array(n).fill(0);let c=code;for(let i=nB;i<n;i++){z[i]=(c%3)-1;c=Math.floor(c/3);}
  if(edges.some(([u,s,v,t])=>u>=nB&&v>=nB&&s*z[u]+t*z[v]>0))continue;
  for(let P=0;P<2**nB;P++){
   const y=z.slice();for(let i=0;i<nB;i++)if((P>>i)&1)y[i]=1;
   let bad=false;
   for(const [u,s,v,t] of edges){
    if(u<nB&&v<nB){
      if(((P>>u)&1)&&((P>>v)&1)){bad=true;break;}
      if((P>>u)&1)y[v]=-1;
      if((P>>v)&1)y[u]=-1;
    }else if(u<nB&&v>=nB){
      if(t*z[v]===1){if((P>>u)&1){bad=true;break;}y[u]=-1;}
      else if(t*z[v]===0&&((P>>u)&1)){bad=true;break;}
    }else if(v<nB&&u>=nB){
      if(s*z[u]===1){if((P>>v)&1){bad=true;break;}y[v]=-1;}
      else if(s*z[u]===0&&((P>>v)&1)){bad=true;break;}
    }
   }
   if(bad)continue;
   checks++;
   const co=edges.map(([u,s,v,t])=>s*y[u]+t*y[v]);assert(co.every(x=>x<=0),"inadmissible");
   const d=y.reduce((a,x,i)=>a+b[i]*x,0),strict=co.some(x=>x<0);
   if(strict?d>=0:d!==0)return{ok:false,y,d,strict,checks};
  }
 }
 return{ok:true,checks};
}

function doubleTest(edges,b){
 const n=b.length,vertex=(i,s)=>2*i+(s===1?0:1);
 const arcs=edges.flatMap(([u,s,v,t])=>[[vertex(u,s),vertex(v,-t)],[vertex(v,t),vertex(u,-s)]]);let checks=0;
 for(let U=0;U<2**(2*n);U++){
   let inc=0,out=false;
   for(const [u,v] of arcs){const x=(U>>u)&1,y=(U>>v)&1;if(x&&!y){out=true;break;}if(!x&&y)inc++;}
   if(out)continue;checks++;
   let d=0;for(let i=0;i<n;i++)d+=b[i]*(((U>>(2*i))&1)-((U>>(2*i+1))&1));
   if(inc?d>=0:d!==0)return{ok:false,U,checks};
 }
 return{ok:true,checks};
}

function test(){
 const b=[8,8,8,5,5,5,5],layouts=[[0,0,1,1,2,2,3,4,5,5,5,6],[0,0,1,1,2,2,3,4,4,5,6,6]];
 const fixed=layouts.map((rows,i)=>{
  const {total,graphs}=allGraphs(rows);let okGraphs=0,okMatchings=0,localChecks=0,doubleChecks=0;
  for(const {edges,count} of graphs){const E=edges.map(([u,v])=>[u,1,v,1]),L=rowTest(E,b),D=doubleTest(E,b);assert(L.ok===D.ok,JSON.stringify({E,L,D}));localChecks+=L.checks;doubleChecks+=D.checks;if(L.ok){okGraphs++;okMatchings+=count;}}
  return {layout:i+1,matchings:total,rowGraphs:graphs.length,positiveRowGraphs:okGraphs,positiveMatchings:okMatchings,localChecks,doubleChecks};
 });
 let seed=20261203;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
 let signed=0,positive=0,localChecks=0,doubleChecks=0;
 for(let k=0;k<320;k++){
  const nb=1+rnd(2),n=7+nb,B=[...b,...Array(nb).fill(0)],E=[];
  const sign=i=>i<7?1:rnd(2)?1:-1;
  for(let i=0;i<7;i+=2){let j=i===6?rnd(n):i+1;E.push([i,1,j,sign(j)]);}
  while(E.length<7+rnd(3)){let i=rnd(n),j=rnd(n);E.push([i,sign(i),j,sign(j)]);}
  const L=rowTest(E,B),D=doubleTest(E,B);assert(L.ok===D.ok,JSON.stringify({E,L,D}));signed++;positive+=Number(L.ok);localChecks+=L.checks;doubleChecks+=D.checks;
 }
 return {fixed,signed:{cases:signed,positive,localChecks,doubleChecks}};
}

console.log(JSON.stringify(test(),null,2));
