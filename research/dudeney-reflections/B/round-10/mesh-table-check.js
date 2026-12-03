// B10: finite support rank and actual local PlacementTable regression.
function verify(log){
 // Exhaustive occurrence graph: K4 plus parallel copies of (0,1),(2,3).
 const E0=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3],[0,1],[2,3]];
 const even=(E,V,z)=>{const d=Array(V).fill(0);E.forEach(([u,v],i)=>{if((z>>BigInt(i))&1n){d[u]^=1;d[v]^=1}});return d.every(x=>x===0)};
 const support=(E,z)=>E.filter((_,i)=>(z>>BigInt(i))&1n);
 const reach=(edges,root)=>{const seen=new Set([root]);let ch=true;while(ch){ch=false;for(const [u,v] of edges)if(seen.has(u)!==seen.has(v)){seen.add(u);seen.add(v);ch=true}}return seen};
 const testMin=(E,z)=>{
  const A=support(E,z),V=new Set(A.flat()),r=reach(A,A[0][0]);
  if(r.size!==V.size||A.length!==V.size)throw Error("minimal rank");
  for(const v of V)if(A.filter(e=>e.includes(v)).length!==2)throw Error("degree2");
 };
 const even0=[];for(let z=0n;z<256n;z++)if(even(E0,4,z))even0.push(z);
 const mins=even0.filter(z=>z!==0n&&!even0.some(w=>w!==0n&&w!==z&&(w&z)===w));mins.forEach(z=>testMin(E0,z));
 log({multigraph:{edges:8,even:even0.length,minimal:mins.length}});
 // Conforming 2 by 2 square mesh, 8 right-isosceles triangles.
 const V=Array.from({length:9},(_,i)=>[i%3,Math.floor(i/3)]),T=[];
 for(let y=0;y<2;y++)for(let x=0;x<2;x++){const a=3*y+x,b=a+1,c=a+3,d=c+1;T.push([a,b,d],[a,d,c])}
 const E=[],em=new Map(),inc=[],cell=[];
 for(let i=0;i<T.length;i++){
  const tr=T[i],ce=[];
  for(let j=0;j<3;j++){const a=tr[j],b=tr[(j+1)%3],key=[a,b].sort((x,y)=>x-y).join(",");let h=em.get(key);if(h===undefined){h=E.length;em.set(key,h);E.push([a,b]);inc.push([])}inc[h].push(i);ce.push(h)}
  cell.push(ce)
 }
 const exterior=T.length;for(const r of inc)if(r.length===1)r.push(exterior);
 const masks=new Map();
 for(let i=0;i<2**T.length;i++){let z=0n;for(let j=0;j<T.length;j++)if((i>>j)&1)for(const e of cell[j])z^=1n<<BigInt(e);if(masks.has(z)||!even(E,V.length,z))throw Error("mesh basis");masks.set(z,i)}
 const all=[];for(let z=0n;z<(1n<<BigInt(E.length));z++)if(even(E,V.length,z)){all.push(z);if(!masks.has(z))throw Error("incomplete basis")}
 if(all.length!==masks.size)throw Error("basis size");
 function connected(ids){const set=new Set(ids),edges=inc.filter(e=>e.every(v=>set.has(v)));return ids.length>0&&reach(edges,ids[0]).size===set.size}
 function angle(tr,v){const a=V[v],b=V[tr.find(x=>x!==v)],c=V[tr.find(x=>x!==v&&x!==tr.find(x=>x!==v))];const dot=(b[0]-a[0])*(c[0]-a[0])+(b[1]-a[1])*(c[1]-a[1]);return dot===0?2:1} // units pi/4
 let accepted=0,rejected=0,zeroRows=0,arcCases=0;
 for(let i=0;i<3**8;i++){
  let a=i,lab=T.map(()=>{const j=a%3;a=Math.floor(a/3);return j});if(new Set(lab).size!==3)continue;
  if(![0,1,2].every(j=>connected(lab.flatMap((x,i)=>x===j?[i]:[]))&&connected([...lab.flatMap((x,i)=>x!==j?[i]:[]),exterior]))){rejected++;continue}
  accepted++;
  const L=[...lab,3],A=[0,1,2].map(j=>inc.reduce((z,[u,v],h)=>L[u]===j!== (L[v]===j)?z^(1n<<BigInt(h)):z,0n));
  for(const z of A){if(z===0n||all.some(w=>w!==0n&&w!==z&&(w&z)===w))throw Error("owner not minimal");testMin(E,z)}
  const cut=A.reduce((x,y)=>x|y,0n),edges=support(E,cut),vertices=new Set(edges.flat());
  if(reach(edges,edges[0][0]).size!==vertices.size)throw Error("cut disconnected");
  const cuts=all.filter(z=>(z&cut)===z);
  if(cuts.length!==8||edges.length+1!==vertices.size+3)throw Error("cut rank");
  let resource=0,roots=0,targets=0;
  const cornerOwners=new Map();
  for(const v of vertices){
   const [x,y]=V[v],boundary=x===0||x===2||y===0||y===2,target=+(boundary&&(x===0||x===2)&&(y===0||y===2));
   const deg=edges.filter(e=>e.includes(v)).length,r=deg-2,inward=boundary?r:0,excess=boundary?0:r;
   const root=+(boundary&&!target&&r>0),split=+(target&&r>0),sums=new Map();
   T.forEach((tr,j)=>{if(tr.includes(v))sums.set(lab[j],(sums.get(lab[j])||0)+angle(tr,v))});
   const ang=[...sums.values()];
   if(ang.reduce((a,b)=>a+b,0)!==(boundary?(target?2:4):8))throw Error("sector total");
   const cv=ang.filter(x=>x<4).length,rf=ang.filter(x=>x>4).length,flat=+(!boundary&&deg>=3&&ang.includes(4)),C=+(!boundary&&deg>=3&&ang.every(x=>x<4));
   if(cv!==rf+target+r+root+2*C+flat||root+split>inward||split>target||flat+C>excess)throw Error("local table");
   if(!target&&!r&&!cv&&!rf){zeroRows++;if(inward||excess||root||split||flat||C)throw Error("nonzero straight row")}
   if(target)cornerOwners.set(v,new Set(sums.keys()));
   roots+=root+split;resource+=r;targets+=target;
  }
  if(resource!==4||roots<2||targets!==4)throw Error("placement totals");
  // Metric premise checked only for colorings where opposite corners
  // have disjoint owner sets. Then the arc inequality must hold.
  const opp=[[0,8],[2,6]],noOpp=opp.every(([v,w])=>[...cornerOwners.get(v)].every(j=>!cornerOwners.get(w).has(j)));
  if(noOpp){
   arcCases++;const c=[...cornerOwners.values()].filter(s=>s.size>1).length;
   if(4+c>2*roots)throw Error("arc packing")
  }
 }
 log({mesh:{V:V.length,E:E.length,C:T.length,even:all.length,accepted,rejected,zeroRows,arcCases}})
}
verify(x=>console.log(JSON.stringify(x)));
