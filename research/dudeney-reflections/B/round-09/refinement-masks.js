// Round 9: direct GF(2) cell-mask inverse; finite regression, not a Lean theorem.
function regression(log){
 const check=(V,E0,C0)=>{
  // Freeze the old mesh before testing a refinement.
  const E=E0.map(r=>r.slice()),C=C0.map(r=>r.slice());
  if(E.length+1!==V+C.length)throw Error("count");
  const b=(x)=>{let r=0n;for(let i=0;i<C.length;i++)if((x>>BigInt(i))&1n)for(const e of C[i])r^=1n<<BigInt(e);return r};
  const even=(x)=>{const d=Array(V).fill(0);E.forEach(([u,v],i)=>{if((x>>BigInt(i))&1n){d[u]^=1;d[v]^=1}});return d.every(z=>!z)};
  const seen=new Set();for(let x=0n;x<(1n<<BigInt(C.length));x++){const y=b(x);if(!even(y)||seen.has(y))throw Error("cell basis");seen.add(y)}
  let ct=0;for(let x=0n;x<(1n<<BigInt(E.length));x++)if(even(x)){ct++;if(!seen.has(x))throw Error("surjectivity")}
  log({V,E:E.length,C:C.length,even:ct});
  return {b,even,seen}
 };
 let V=4,E=[[0,1],[1,2],[2,3],[3,0]],C=[[0,1,2,3]];
 check(V,E,C);
 function subdiv(e){
  const old=check(V,E,C),oldE=E.length,[u,v]=E[e];
  E[e]=[u,V];E.push([V,v]);V++;
  C=C.map(r=>r.includes(e)?r.flatMap(i=>i===e?[e,oldE]:[i]):r);
  const now=check(V,E,C);
  for(let z=0n;z<(1n<<BigInt(C.length));z++){
   const x=old.b(z),lift=x|(((x>>BigInt(e))&1n)<<BigInt(oldE));
   if(lift!==now.b(z))throw Error("subdivision commutation")
  }
 }
 function chord(c,i,j,u,v){
  const oldC=C.length,oldE=E.length,old=check(V,E,C),r=C[c];
  const a=r.slice(i,j),b=r.slice(j).concat(r.slice(0,i));
  if(!a.length||!b.length)throw Error("empty arc");
  E.push([u,v]);C[c]=[...a,oldE];C.push([...b,oldE]);
  const now=check(V,E,C);
  const lift=x=>x|(((x>>BigInt(c))&1n)<<BigInt(oldC));
  for(let z=0n;z<(1n<<BigInt(oldC));z++)if(now.b(lift(z))!==old.b(z))throw Error("chord inclusion");
  const oldMap=new Map();for(let x=0n;x<(1n<<BigInt(oldC));x++)oldMap.set(old.b(x),x);
  for(const z of now.seen){
   const bit=(z>>BigInt(oldE))&1n;
   const reduced=z^(bit?now.b(1n<<BigInt(c)):0n);
   if((reduced>>BigInt(oldE))!==0n||!oldMap.has(reduced))throw Error("inverse decode");
   const pre=lift(oldMap.get(reduced))^(bit<<BigInt(c));
   if(now.b(pre)!==z)throw Error("inverse failed")
  }
 }
 subdiv(0);subdiv(2);
 chord(0,1,4,4,5);
 chord(0,1,3,1,5);
 const {b,seen}=check(V,E,C);
 const D=E.map((_,e)=>{const ids=C.flatMap((r,i)=>r.includes(e)?[i]:[]);if(ids.length===1)ids.push(C.length);if(ids.length!==2)throw Error("dual");return ids});
 function connected(S){if(!S.length)return false;const ss=new Set(S),r=new Set([S[0]]);let changed=true;while(changed){changed=false;for(const [i,j] of D)if(ss.has(i)&&ss.has(j)&&r.has(i)!==r.has(j)){r.add(i);r.add(j);changed=true}}return r.size===ss.size}
 let accepted=0,checked=0;
 for(let k=1;k<=C.length;k++)for(let z=0;z<k**C.length;z++){
  let q=z;const labels=C.map(()=>{const a=q%k;q=Math.floor(q/k);return a});
  if(new Set(labels).size!==k)continue;checked++;
  const groups=Array.from({length:k},(_,i)=>labels.flatMap((x,j)=>x===i?[j]:[]));
  if(!groups.every(g=>connected(g)&&connected([...labels.flatMap((_,j)=>g.includes(j)?[]:[j]),C.length])))continue;
  accepted++;const masks=groups.map(g=>b(g.reduce((r,j)=>r|(1n<<BigInt(j)),0n)));
  for(const A of masks)for(const z of seen)if((z&A)===z&&z!==0n&&z!==A)throw Error("owner minimality");
  const cut=masks.reduce((x,y)=>x|y,0n),actual=new Set([...seen].filter(z=>(z&cut)===z));
  const expected=new Set();for(let x=0;x<2**k;x++){let z=0n;for(let i=0;i<k;i++)if((x>>i)&1)z^=masks[i];expected.add(z)}
  if(actual.size!==2**k||expected.size!==actual.size||[...actual].some(z=>!expected.has(z)))throw Error("cut equivalence");
 }
 log({colorings:checked,dualConnectedBoth:accepted});
}
regression(x=>console.log(JSON.stringify(x)));
