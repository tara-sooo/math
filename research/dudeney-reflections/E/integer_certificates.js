function assert(ok,msg="assertion failed"){if(!ok)throw Error(msg)}

function div(n,arcs,g){const d=Array(n).fill(0);arcs.forEach(([u,v],i)=>{d[u]+=g[i];d[v]-=g[i]});return d}

function route(n,arcs,b,lower,upper=null){
  assert(b.reduce((s,x)=>s+x,0)===0,"unbalanced supply");
  const g=arcs.map(()=>lower),d=div(n,arcs,g),r=b.map((x,i)=>x-d[i]);
  for(;;){
    const s=r.findIndex(x=>x>0);
    if(s<0){assert(r.every(x=>x===0));return {ok:true,g}}
    const prev=Array(n).fill(null),seen=Array(n).fill(false),q=[s];seen[s]=true;let t=-1;
    for(let j=0;j<q.length&&t<0;j++){
      const u=q[j];if(r[u]<0){t=u;break}
      arcs.forEach(([x,y],i)=>{
        if(x===u&&!seen[y]&&(upper===null||g[i]<upper)){seen[y]=true;prev[y]=[u,i,1];q.push(y)}
        if(y===u&&!seen[x]&&g[i]>lower){seen[x]=true;prev[x]=[u,i,-1];q.push(x)}
      });
    }
    if(t<0)return {ok:false,U:seen};
    let delta=Math.min(r[s],-r[t]);
    for(let v=t;v!==s;){const [u,i,sgn]=prev[v];if(sgn<0)delta=Math.min(delta,g[i]-lower);else if(upper!==null)delta=Math.min(delta,upper-g[i]);v=u}
    assert(Number.isInteger(delta)&&delta>0);
    for(let v=t;v!==s;){const [u,i,sgn]=prev[v];g[i]+=sgn*delta;v=u}
    r[s]-=delta;r[t]+=delta;
  }
}

function doubleCover(n,edges){
  const node=(v,s)=>2*v+(s===1?0:1),arcs=[];
  for(const [u,s,v,t] of edges){arcs.push([node(u,s),node(v,-t)],[node(v,t),node(u,-s)])}
  return arcs
}

function doubleSupply(types,T,S){return types.flatMap(t=>{const k=t==="T"?T:t==="S"?S:0;return [k,-k]})}

function signedDiv(n,edges,x){const d=Array(n).fill(0);edges.forEach(([u,s,v,t],i)=>{d[u]+=s*x[i];d[v]+=t*x[i]});return d}

function lengthCertificate(types,edges){
  const m=edges.length,n=types.length;assert(m>0);
  const arcs=doubleCover(n,edges),N=2*m,b=doubleSupply(types,8,5),res=route(2*n,arcs,b.map(x=>N*x),1);
  if(!res.ok)return res;
  const h=edges.map((_,i)=>res.g[2*i]+res.g[2*i+1]);
  const target=types.map(t=>2*N*(t==="T"?8:t==="S"?5:0));
  assert(signedDiv(n,edges,h).every((x,i)=>x===target[i]),"signed equations");
  assert(h.every(x=>x>=2&&x<=180*m+2),"integer bounds");
  return {ok:true,h,denominator:8*N}
}

function radicalSign(p,q){
  if(p===0)return Math.sign(q);if(q===0||Math.sign(p)===Math.sign(q))return Math.sign(p);
  const lhs=BigInt(Math.abs(2*p))**4n,rhs=3n*BigInt(Math.abs(q))**4n;
  return lhs===rhs?0:lhs>rhs?Math.sign(p):Math.sign(q)
}

function cutCounts(arcs,U){let out=0,inn=0;for(const [u,v] of arcs){if(U[u]&&!U[v])out++;if(!U[u]&&U[v])inn++}return [out,inn]}

function lengthCutViolation(types,edges,U){
  const arcs=doubleCover(types.length,edges),[out,inn]=cutCounts(arcs,U);
  if(out!==0)return false;
  let p=0,q=0;
  types.forEach((t,i)=>{const v=Number(U[2*i])-Number(U[2*i+1]);if(t==="T")p+=v;if(t==="S")q+=v});
  const s=radicalSign(p,q);
  return inn===0?s!==0:s>=0
}

function everyCut(n,pred){for(let mask=0;mask<2**n;mask++){const U=Array.from({length:n},(_,i)=>Boolean(mask&(1<<i)));if(!pred(U))return false}return true}

function angleCertificate(n,arcs,w){
  const m=arcs.length;if(m===0)return {ok:w.every(x=>x===0),g:[]};
  return route(n,arcs,w.map(x=>m*x),1,6*m-1)
}

function selfTest(){
 let count=0;for(let p=-3;p<=3;p++)for(let q=-4;q<=4;q++){assert(radicalSign(p,q)===Math.sign(8*p+5*q));count++}
 let seed=19261203;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 let lenOK=0,lenNO=0,lenCuts=0,angleOK=0,angleNO=0;
 const check=(types,edges,exhaustive)=>{
   const r=lengthCertificate(types,edges),n=types.length;
   if(r.ok){
     lenOK++;
     const b=doubleSupply(types,6,4),u=route(2*n,doubleCover(n,edges),b,0);
     assert(u.ok,"nonnegative endpoint");
     assert(div(2*n,doubleCover(n,edges),u.g).every((x,i)=>x===b[i]));
   }else{lenNO++;assert(lengthCutViolation(types,edges,r.U),"bad negative witness")}
   if(exhaustive){lenCuts++;assert(r.ok===everyCut(2*n,U=>!lengthCutViolation(types,edges,U)),"length cut mismatch")}
 };
 check(["T","T","T","S","S","S","S"],Array.from({length:7},(_,i)=>[i,1,i,1]),true);
 check(["T","T","T","S","S","S","S","B","B"],[...Array.from({length:7},(_,i)=>[i,1,i,1]),[7,1,7,-1],[8,1,8,-1]],true);
 for(let k=0;k<240;k++){const n=2+rnd(3),types=Array.from({length:n},(_,i)=>i===0?"T":i===1?"S":["T","S","B"][rnd(3)]),edges=Array.from({length:1+rnd(7)},()=>[rnd(n),rnd(2)?1:-1,rnd(n),rnd(2)?1:-1]);check(types,edges,true)}
 for(let k=0;k<60;k++){const n=7+rnd(3),types=Array.from({length:n},(_,i)=>i<3?"T":i<7?"S":"B"),edges=Array.from({length:7+rnd(3)},()=>{const u=rnd(n),v=rnd(n);return[u,u<7?1:rnd(2)?1:-1,v,v<7?1:rnd(2)?1:-1]});check(types,edges,false)}
 for(let k=0;k<500;k++){
   const n=2+rnd(5),m=1+rnd(13),arcs=Array.from({length:m},()=>[rnd(n),rnd(n)]);
   let w;if(k%2===0)w=div(n,arcs,arcs.map(()=>1+rnd(5)));else{w=Array.from({length:n-1},()=>rnd(19)-9);w.push(-w.reduce((a,b)=>a+b,0))}
   const r=angleCertificate(n,arcs,w);
   const cut=everyCut(n,U=>{const [o,i]=cutCounts(arcs,U),W=w.reduce((s,x,v)=>s+(U[v]?x:0),0);return o+i===0?W===0:-6*i<W&&W<6*o});
   assert(r.ok===cut,"angle cut mismatch");
   if(r.ok){angleOK++;assert(r.g.every(x=>1<=x&&x<=6*m-1));assert(div(n,arcs,r.g).every((x,i)=>x===m*w[i]))}
   else{angleNO++;const [o,i]=cutCounts(arcs,r.U),W=w.reduce((s,x,v)=>s+(r.U[v]?x:0),0);assert(m*W>(6*m-1)*o-i,"invalid angle rejection cut")}
 }
 return {radicalSignPairs:count,lengthCases:lenOK+lenNO,lengthFeasible:lenOK,lengthInfeasible:lenNO,lengthExhaustiveCutComparisons:lenCuts,angleCases:angleOK+angleNO,angleFeasible:angleOK,angleInfeasible:angleNO};
}

console.log(JSON.stringify(selfTest(),null,2));
