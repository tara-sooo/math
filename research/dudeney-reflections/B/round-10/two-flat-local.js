// B10: two-flat 4B saturated terminal model plus marked local flag and owner tests.
function run(log,all=false,emit=()=>{}){
const A=[4,0,1,2],B=[2,1,1,1],C=[0,2,1,0],H=[2,3,2,1];
const Z=()=>Array(7).fill(0),sum=a=>a.reduce((x,y)=>x+y,0),add=(a,b)=>a.map((x,i)=>x+b[i]),tot=a=>a.reduce(add,Z()),Bcnt=a=>a[2]+a[3],F=a=>a[6],J=a=>sum(a.slice(0,4)),split=a=>a[0]+a[1],cc=a=>Bcnt(a)+2*a[4]+F(a);
function* product(xs,i=0,p=[]){if(i===xs.length){yield p;return}for(const x of xs[i])yield* product(xs,i+1,[...p,x])}
function* loc(t,p,i=0,a=[]){const w=[1,2,1,2,1,1,1];if(i===7){if(!p&&split(a)<=t)yield a;return}for(let z=0;z*w[i]<=p;z++)yield* loc(t,p-z*w[i],i+1,[...a,z])}
const cmp=(a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b));
const k=x=>JSON.stringify(x);
function tree(t,s,a,b){
 const counts=new Map();
 for(const [t0,h,v,sg] of [[t,1,a,1],[s,2,b,-1]]){
  const [c1,c2,b1,b2,C,R,F]=v;
  for(const [d,w,neg,m] of [[1,h,0,t0-c1-c2],[2,4+h,0,c1],[3,8+h,0,c2],[2,4,0,b1+F],[3,8,0,b2],[3,4,0,C],[3,4,1,R]]){
   if(m){const key=k([d,sg*w,sg,neg]);counts.set(key,(counts.get(key)||0)+m)}
  }
 }
 const types=[...counts.keys()].map(JSON.parse), init=[...counts.values()];
 const wt=c=>sum(c.map((x,i)=>x*types[i][1])),ex=c=>sum(c.map((x,i)=>x*(types[i][0]-2))),small=z=>0<Math.abs(z)&&Math.abs(z)<4;
 const memo=new Map();
 function ok(c){
  const key=k(c);if(memo.has(key))return memo.get(key);
  const z=wt(c);if(!small(z)||ex(c)!==-1){memo.set(key,false);return false}
  for(let i=0;i<c.length;i++)if(c[i]){
   const [d,w,sg,neg]=types[i],r=c.slice();r[i]--;const pn=+(sg*z<0);
   if(d===1){if(!sum(r)&&pn===neg){memo.set(key,true);return true}}
   else if(d===2){const q=wt(r);if(small(q)&&pn+(sg*q>0?1:0)===neg&&ok(r)){memo.set(key,true);return true}}
   else for(const x of product(r.map(v=>Array.from({length:v+1},(_,j)=>j)))){
    const y=r.map((v,j)=>v-x[j]),q=wt(x),qq=wt(y);
    if(cmp(x,y)>0)continue;
    if(small(q)&&small(qq)&&pn+(sg*q>0?1:0)+(sg*qq>0?1:0)===neg&&ok(x)&&ok(y)){memo.set(key,true);return true}
   }
  }
  memo.set(key,false);return false;
 }
 if(wt(init)!==0||ex(init)!==-2)throw Error("tree sums");
 const i=types.findIndex(x=>x[0]===1);if(i<0)return false;
 init[i]--;return ok(init)
}
function opts([t,s,p,q]){const m=p+q+2-t-s;return [...product([[...loc(t,p)],[...loc(s,q)]])].filter(([a,b])=>Bcnt(a)+Bcnt(b)+F(a)+F(b)===m&&tree(t,s,a,b))}
function* perms(xs){const counts=new Map();for(const x of xs){const s=k(x);counts.set(s,(counts.get(s)||0)+1)}const keys=[...counts.keys()].sort();function* rec(p){if(p.length===xs.length){yield p;return}for(const s of keys)if(counts.get(s)){counts.set(s,counts.get(s)-1);yield* rec([...p,JSON.parse(s)]);counts.set(s,counts.get(s)+1)}}yield* rec([])}
function* comb(n,m,lo=0,p=[]){if(!m){yield p;return}for(let x=lo;x<n;x++)yield* comb(n,m-1,x,[...p,x])}
const pair=(a,b)=>a<b?`${a},${b}`:`${b},${a}`;
function ownerok(n,rs,cap){
 const j=rs.length;if(j<2)return false;
 for(const os of product(Array.from({length:j-1},()=>[0,1,2]))){
  const o=[0,...os];if(o.some((v,i)=>v===o[(i+1)%j]))continue;
  const sets=[new Set(),new Set(),new Set()];
  for(let i=0;i<j;i++){
   const [x,z,d]=rs[i],y=rs[(i+1)%j][0]+(i===j-1?2*n:0);
   for(let v=0;v<4*n;v+=2)if(x<=v&&v<=y)sets[o[i]].add(v/2%n);
   if(x%2===0&&d===2)sets[3-o[(i+j-1)%j]-o[i]].add(x/2);
  }
  if(sets.some(s=>s.size>cap))continue;
  if(n===4&&sets.some(s=>[...s].some(v=>s.has((v+2)%4))))continue;
  return true;
 }return false
}
const cache=new Map();
function layouts(n,recs,cap){
 const key=k([n,recs,cap]);if(cache.has(key))return cache.get(key);
 const corners=[],opens=[],ans=new Map();
 for(let i=0;i<recs.length;i++){const [t,c1,c2,b1,b2]=recs[i];for(let j=0;j<t-c1-c2;j++)corners.push([i,0]);for(let j=0;j<c1;j++)corners.push([i,1]);for(let j=0;j<c2;j++)corners.push([i,2]);for(let j=0;j<b1;j++)opens.push([i,1]);for(let j=0;j<b2;j++)opens.push([i,2])}
 for(const c of perms(corners)){
  const ck=k(c);if(c.some((_,j)=>k(c.slice(j).concat(c.slice(0,j)))<ck))continue;
  for(const idx of comb(n,opens.length))for(const os of perms(opens)){
   const rs=c.flatMap(([z,d],i)=>d?[[2*i,z,d]]:[]);os.forEach(([z,d],i)=>rs.push([2*idx[i]+1,z,d]));rs.sort((a,b)=>a[0]-b[0]);
   if(!ownerok(n,rs,cap))continue;
   const rows=c.map(([z],i)=>[[z,`${n}c${i}`,c[i][1]]]);os.forEach(([z],i)=>rows[idx[i]].push([z,`${n}r${i}`,os[i][1]]));rows.forEach((r,i)=>r.push([c[(i+1)%n][0],`${n}c${(i+1)%n}`,c[(i+1)%n][1]]));
   const r=rows.map(row=>row.slice(1).map((y,j)=>[row[j],y]));
   ans.set(k(r),r)
  }
 }
 const out=[...ans.values()];cache.set(key,out);return out
}
const colorOf=e=>pair(e[0][0],e[1][0]);
const cnt=xs=>{const m=new Map();for(const x of xs)m.set(x,(m.get(x)||0)+1);return m};
const even=xs=>[...cnt(xs).values()].every(x=>x%2===0);
const layout=(sig,rec,i)=>layouts(i===0?8:4,sig.map((s,j)=>[s[i],...rec[j][i].slice(0,4)]),i===0?4:2);


const counters={layouts:0,variants:0,parity:0,match:0,rowPass:0};
function* splitVariants(s,flats){
 const wh=s.flatMap((r,i)=>r.length===1?[[i+8+":0",r[0]]]:[]);
 if(wh.length!==2)throw Error("not saturation");
 for(const ww of [wh,wh.slice().reverse()]){
  // Two separate partial-overlap components, one flat in each.
  // Both long terminals have length 1 and mate the assigned whole side.
  for(const bits of product([[0,1],[0,1]])){
   const ts=[],forced=[];
   for(let i=0;i<2;i++){
    const [w,e]=ww[i],u=e[bits[i]][0],v=e[1-bits[i]][0],x=[u,"x"+i],y=[v,"y"+i],ff=[flats[i].c,"f"+i],rr=12+i;
    ts.push([rr,1,"1",[x,y],"L"+i],[rr,-1,"?",[ff,x],"a"+i],[rr,-1,"?",[y,ff],"b"+i]);forced.push(["L"+i,w])
   }
   yield {kind:"separate-long",ts,forced,R:14};
  }
  // Both charged terminals are unit genuine shorts. The two maximal long
  // terminals have equal length >1 and must mate each other.
  if(ww.every(([w,e],i)=>e.some(v=>v[0]===flats[i].c))){
   const u=ww.map(([w,e],i)=>e.find(v=>v[0]!==flats[i].c)[0]);
   if(u[0]===u[1])throw Error("square colors not singleton");
   for(const bits of product([[0,1],[0,1]])){
    const ts=[],forced=[["L0","L1"]];
    for(let i=0;i<2;i++){
     const rr=12+i,ff=[flats[i].c,"f"+i],z=[[u[i],"unit"+i],[u[1-i],"small"+i]],x=z[bits[i]],y=z[1-bits[i]],a=bits[i]===0,b=bits[i]===1;
     ts.push([rr,1,"large",[x,y],"L"+i],[rr,-1,a?"1":"small",[ff,x],"a"+i],[rr,-1,b?"1":"small",[y,ff],"b"+i]);
     forced.push([a?"a"+i:"b"+i,ww[i][0]])
    }
    yield {kind:"separate-short",ts,forced,R:14}
   }
  }
  // Staggered overlap on a line in one placement: x--f0--f1--y.
  // Longs [x,f1] and [y,f0], shorts [f0,x] and [f1,y].
  // Both longs must be unit. Their opposite short lengths are equal
  // by the signed row L0+b0-L1-a0=0. Keep endpoint identity at f0/f1.
  if(flats[0].pl===flats[1].pl&&ww[0][1].some(v=>v[0]===flats[1].c)&&ww[1][1].some(v=>v[0]===flats[0].c)){
   const x=[ww[0][1].find(v=>v[0]!==flats[1].c)[0],"x0"],y=[ww[1][1].find(v=>v[0]!==flats[0].c)[0],"y0"],f0=[flats[0].c,"f0"],f1=[flats[1].c,"f1"];
   // Reversal of line/bank orientation is allowed, since both endpoint
   // permutations at each pairing are tried in the test.
   const ts=[[12,1,"1",[x,f1],"L0"],[12,-1,"1",[y,f0],"L1"],[12,-1,"small",[f0,x],"a0"],[12,1,"small",[f1,y],"b0"]];
   for(const rev of [false,true])yield {kind:"overlap",ts:rev?ts.map(t=>[t[0],t[1],t[2],t[3].slice().reverse(),t[4]]):ts,forced:[["L0",ww[0][0]],["L1",ww[1][0]]],R:13}
  }
 }
}
function lengthFeasible(cols,R){
 const N=cols.length,mat=Array.from({length:R},(_,i)=>[...Array(N).fill(0n),BigInt(i<8),BigInt(8<=i&&i<12)]);
 cols.forEach((c,j)=>c.forEach(([r,z])=>mat[r][j]+=BigInt(z)));
 const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){const c=a%b;a=b;b=c}return a};
 const exact=(p,q)=>{if(p===0n)return q>0n?1:q<0n?-1:0;if(p<0n)return -exact(-p,-q);if(q>=0n)return 1;const z=p**4n-4n*p*p*q*q-4n*q**4n;return z>0n?1:z<0n?-1:0};
 let row=0;const piv=[];
 for(let j=0;j<N;j++){
  const i=mat.findIndex((r,l)=>l>=row&&r[j]!==0n);if(i<0)continue;
  [mat[i],mat[row]]=[mat[row],mat[i]];const a=mat[row][j];
  for(let l=0;l<R;l++)if(l!==row&&mat[l][j]){
   const b=mat[l][j],g=gcd(a,b);let r=mat[l].map((x,h)=>x*(a/g)-mat[row][h]*(b/g));const d=r.reduce(gcd,0n);if(d)r=r.map(x=>x/d);mat[l]=r
  }
  piv.push(j);row++
 }
 for(let i=row;i<R;i++)if(mat[i][N]||mat[i][N+1])return false;
 for(let i=0;i<piv.length;i++){const j=piv[i],r=mat[i];if(r.slice(0,N).every((x,h)=>h===j||x===0n)){
  const sg=r[j]>0n?1n:-1n;if(exact(r[N]*sg,r[N+1]*sg)<=0)return false
 }}
 return true
}
function owners(rows,offset,cap){
 const ts=rows.flatMap((r,i)=>r.map((e,j)=>[e,(i+offset)+":"+j]));
 const roots=ts.flatMap(([e,id],i)=>e[0][2]>0?[i]:[]);
 if(roots.length<2)return [];
 const out=[];
 for(const rest of product(Array.from({length:roots.length-1},()=>[0,1,2]))){
  const o=[0,...rest];if(o.some((x,i)=>x===o[(i+1)%o.length]))continue;
  const sets=[new Set(),new Set(),new Set()],labels={};
  for(let i=0;i<roots.length;i++){
   const start=roots[i],end=roots[(i+1)%roots.length]+(i===roots.length-1?ts.length:0);
   for(let j=start;j<end;j++){
    const [e,id]=ts[j%ts.length];labels[id]=o[i];
    for(const v of e)if(v[1].includes("c"))sets[o[i]].add(+v[1].split("c")[1])
   }
   const v=ts[start][0][0];if(v[1].includes("c")&&v[2]===2)sets[3-o[(i+o.length-1)%o.length]-o[i]].add(+v[1].split("c")[1]);
  }
  if(sets.some(x=>x.size>cap))continue;
  if(cap===2&&sets.some(x=>[...x].some(v=>x.has((v+2)%4))))continue;
  out.push(labels)
 }
 return out
}
const ownerCache=new Map(),localStats=CounterDummy();
function CounterDummy(){return {local:0,owner:0,match:0,accepted:0}}
function ownerChoices(p,s,v){
 const key=k([p,s,v.kind]);if(ownerCache.has(key))return ownerCache.get(key);
 const out=[];
 for(const a of owners(p,0,4))for(const b of owners(s,8,2))for(const q of perms([0,1,2])){
  if(v.kind==="overlap")out.push({...a,...b,L0:q[0],L1:q[1],a0:q[2],b0:q[2]});
  else for(const r of perms([0,1,2]))out.push({...a,...b,L0:q[0],a0:q[1],b0:q[2],L1:r[0],a1:r[1],b1:r[2]})
 }
 ownerCache.set(key,out);return out
}
// ds: [component, point a, point b, terminal ID a, role a, terminal ID b, role b].
// Role 0 = initial end, 1 = final end in owner's CCW boundary.
function routeOK(p,s,v,sig,rec,flats,ds){
 const vs=v.ts.map(t=>t[3]);
 const markPlace=new Map();for(const e of vs)for(const x of e)if(x[1][0]!=="f"){
  const i=v.kind==="overlap"?0:+x[1].slice(-1);markPlace.set(x[1],flats[i].pl===0?1:-1)
 }
 const nodes=new Map();for(const e of p.concat(s).flat())for(const v of e)nodes.set(v[1],v);
 const choices=ownerChoices(p,s,v);let mask=(1n<<BigInt(choices.length))-1n;
 if(!mask)return false;

 for(let c=0;c<sig.length;c++){
  const n=[];
  for(const v of nodes.values())if(v[0]===c){const sg=v[1][0]==="8"?1:-1,r=v[2],h=sg===1?1:2;n.push([v[1],r+1,sg*(4*r+(v[1].includes("c")?h:0)),sg,0])}
  for(let j=0;j<2;j++)for(let a=4;a<7;a++)for(let i=0;i<rec[c][j][a];i++){
   const sg=j===0?1:-1;n.push([a===6?"f"+flats.findIndex(z=>z.c===c&&z.pl===j):'i'+c+'_'+j+'_'+a+'_'+i,a===6?2:3,sg*4,sg,+(a===5)])
  }
  if(sum(n.map(v=>v[1]-2))!==-2||sum(n.map(v=>v[2]))!==0)throw Error("bad inventory");
  const mark=[...new Set(vs.flat().filter(v=>v[0]===c&&v[1][0]!=="f").map(v=>v[1]))];
  const demands=ds.filter(d=>d[0]===c);
  const seq=n.flatMap((v,i)=>Array(v[1]-1).fill(i));
  let cm=0n;
  for(const order of perms(seq)){
   const d=n.map(v=>v[1]),edges=[];
   for(const i of order){const j=d.indexOf(1);if(j<0)throw Error("Pruefer");edges.push([i,j]);d[i]--;d[j]=0}
   const leaves=d.flatMap((x,i)=>x===1?[i]:[]);if(leaves.length!==2)throw Error("Pruefer leaves");edges.push(leaves);
   const adj=n.map(()=>[]);edges.forEach(([i,j])=>{adj[i].push(j);adj[j].push(i)});
   let good=true;
   function flow(i,p){
    const children=adj[i].filter(j=>j!==p).map(j=>flow(j,i)),z=n[i][2]+sum(children);
    if(p>=0&&(!z||Math.abs(z)>=4))good=false;
    const out=children.map(x=>-x);if(p>=0)out.push(z);
    if(out.filter(x=>n[i][3]*x<0).length!==n[i][4])good=false;
    return z
   }
   if(flow(0,-1)!==0||!good)continue;
   const positions=m=>[...n.flatMap((vv,i)=>vv[0]!=="f"+(v.kind==="overlap"?-1:+m.slice(-1))&&vv[3]===markPlace.get(m)?[[0,i]]:[]),...edges.map((_,i)=>[1,i])];
   for(const pos of product(mark.map(positions))){
    if(pos.length===2&&pos[0][0]===0&&k(pos[0])===k(pos[1]))continue;
    const swaps=pos.length===2&&pos[0][0]===1&&k(pos[0])===k(pos[1])?[false,true]:[false];
    for(const rev of swaps){
     const id=new Map(n.map((v,i)=>[v[0],i]));let N=n.length;const e=[];
     pos.forEach(([typ,i],j)=>{if(typ===0)id.set(mark[j],i);else id.set(mark[j],N++)});
     edges.forEach(([i,j],h)=>{
      let mid=pos.flatMap(([typ,index],l)=>typ===1&&index===h?[id.get(mark[l])]:[]);if(rev)mid.reverse();
      const z=[i,...mid,j];for(let l=1;l<z.length;l++)e.push([z[l-1],z[l]])
     });
     const g=Array.from({length:N},()=>[]);e.forEach(([i,j],l)=>{g[i].push([j,l]);g[j].push([i,l])});
     const ports=Array.from({length:N},()=>[]),use=Array(e.length).fill(0);
     let ok=true;
     for(let di=0;di<demands.length;di++){
      const [,a,b,ta,ra,tb,rb]=demands[di],u=id.get(a),v=id.get(b);
      if(u===undefined||v===undefined)throw Error("unlocated endpoint");
      if(u===v){ok=false;break}
      const par=new Map([[u,[-1,-1]]]),stack=[u];
      while(stack.length&&!par.has(v)){const i=stack.pop();for(const [j,h] of g[i])if(!par.has(j)){par.set(j,[i,h]);stack.push(j)}}
      let i=v;while(i!==u){
       const [j,h]=par.get(i);if(++use[h]>2){ok=false;break}
       ports[i].push({h,di,tag:i===v?b:null,term:i===v?tb:null,role:i===v?rb:null});
       ports[j].push({h,di,tag:j===u?a:null,term:j===u?ta:null,role:j===u?ra:null});i=j
      }if(!ok)break
     }
     if(!ok||use.some(x=>x!==2))continue;
     const eqs=[],diffs=[];
     for(let v=0;v<N&&ok;v++){
      const ps=ports[v],sectors=g[v].map(x=>x[1]),by=sectors.map(h=>ps.flatMap((p,j)=>p.h===h?[j]:[]));
      if(by.some(x=>x.length!==2))throw Error("port count");
      // Two constraints: each sector's two ports have opposite CCW roles,
      // and local ray identifications pair opposite roles.
      const xor=[],local=[];
      for(const a of by)xor.push(a);
      const transit=new Map();
      ps.forEach((p,j)=>{if(p.tag===null){if(!transit.has(p.di))transit.set(p.di,[]);transit.get(p.di).push(j)}});
      for(const a of transit.values()){if(a.length!==2||ps[a[0]].h===ps[a[1]].h){ok=false;break}local.push(a)}
      for(const m of mark)if(id.get(m)===v){
       const a=ps.flatMap((p,j)=>p.tag===m?[j]:[]);if(a.length!==2||ps[a[0]].h===ps[a[1]].h){ok=false;break}local.push(a)
      }
      if(!ok)break;
      xor.push(...local);
      const reach=new Set([sectors[0]]);let change=true;
      while(change){change=false;for(const [a,b] of local){const x=ps[a].h,y=ps[b].h;if(reach.has(x)!==reach.has(y)){reach.add(x);reach.add(y);change=true}}}
      if(reach.size!==sectors.length){ok=false;break}
      // Exactly two boundary/flat unpaired ports, otherwise all ports paired.
      const open=ps.length-2*local.length;
      const boundary=v<n.length&&/^[48][cr]/.test(n[v][0]),isFlat=v<n.length&&/^f[01]$/.test(n[v][0]);
      if(open!==(boundary||isFlat?2:0)){ok=false;break}
      // Fixed CCW role of every terminal flag. Check all role assignments
      // (at most six bits at a vertex), with opposite roles across pairings.
      let orient=false;
      for(let z=0;z<2**ps.length;z++){
       if(ps.some((p,j)=>p.role!==null&&((z>>j)&1)!==p.role))continue;
       if(xor.every(([a,b])=>((z>>a)&1)!==((z>>b)&1))){orient=true;break}
      }
      if(!orient){ok=false;break}
      // Terminals at one material sector have same owner; at different
      // sectors different owners. Missing labels extend using <=3 owners.
      const labs=by.map(a=>a.map(j=>ps[j].term).filter(x=>x!==null));
      for(const a of labs)if(a.length===2)eqs.push(a);
      for(let i=0;i<labs.length;i++)for(let j=0;j<i;j++)for(const a of labs[i])for(const b of labs[j])diffs.push([a,b]);
     }
     if(!ok)continue;localStats.local++;
     for(let i=0;i<choices.length;i++)if((mask>>BigInt(i))&1n){
      const o=choices[i];
      if(eqs.every(([a,b])=>o[a]===o[b])&&diffs.every(([a,b])=>o[a]!==o[b]))cm|=1n<<BigInt(i)
     }
     if((cm&mask)===mask)break;
    }if((cm&mask)===mask)break
   }if((cm&mask)===mask)break
  }
  mask&=cm;if(!mask)return false
 }
 localStats.owner++;return true
}

function scalar2(p,s,v,sig,rec,flats){
 const terms=[];
 for(let i=0;i<12;i++){const r=i<8?p[i]:s[i-8];r.forEach((e,j)=>terms.push([i,1,r.length===1?(i<8?"b":"1"):"?",e,i+":"+j]))}
 terms.push(...v.ts);
 const colors=[...new Set(terms.map(x=>colorOf(x[3])))].sort(),force=new Map(v.forced.flatMap(([a,b])=>[[a,b],[b,a]]));
 if(!even(terms.map(x=>colorOf(x[3]))))return false;
 counters.parity++;
 function* match(g){
  if(!g.length){yield [];return}
  const [r,z,l,e,a]=g[0];
  for(let j=1;j<g.length;j++){
   const [s,w,m,h,b]=g[j];
   if(force.has(a)&&force.get(a)!==b||force.has(b)&&force.get(b)!==a)continue;
   if(l!=="?"&&m!=="?"&&l!==m)continue;
   if((l==="1"&&s<12&&m!=="1")||(m==="1"&&r<12&&l!=="1"))continue;
   // At this stage x/y unknown physical coincidence is relaxed, not asserted.
   for(const q of [h,h.slice().reverse()]){
    if(!e.every((x,i)=>x[0]===q[i][0]&&x[1]!==q[i][1]))continue;
    for(const rest of match(g.slice(1,j).concat(g.slice(j+1))))yield [{col:[[r,z],[s,w]],mate:[a,b],swap:q!==h,ds:e.map((x,i)=>[x[0],x[1],q[i][1],a,i,b,q===h?i:1-i])},...rest]
   }
  }
 }
 const groups=colors.map(c=>{const uniq=new Map();for(const a of match(terms.filter(t=>colorOf(t[3])===c))){const rows=a.map(c=>c.col.sort(cmp)).sort(cmp),ds=a.flatMap(c=>c.ds).sort(cmp);uniq.set(k([rows,ds]),{rows,ds,mates:a.map(c=>[...c.mate,c.swap])})}return [...uniq.values()]});
 let first=null;
 for(const cs of product(groups)){
  counters.match++;const rows=cs.flatMap(c=>c.rows);
  if(lengthFeasible(rows,v.R)&&routeOK(p,s,v,sig,rec,flats,cs.flatMap(c=>c.ds))){counters.rowPass++;const w={p,s,variant:v,rows,ds:cs.flatMap(c=>c.ds),mates:cs.flatMap(c=>c.mates)};if(!all)return w;if(!first)first=w;emit({rec,flats,...w})}
 }
 return first
}
const sig=[B,B,B,B],out=[];
for(const rec of product(sig.map(opts))){
 if(rec.some((r,i)=>i>0&&cmp(rec[i-1],r)>0))continue;
 const ap=tot(rec.map(r=>r[0])),bs=tot(rec.map(r=>r[1])),f=F(ap)+F(bs);
 if(f!==2||J(ap)<2||J(bs)<2||!Bcnt(bs)||bs[0]+2*bs[1]>2||4+split(bs)>2*J(bs)||cc(bs)-cc(ap)!==4)continue;
 if(8+split(ap)>4*J(ap)||8+ap[0]+2*ap[1]>12||Bcnt(ap)!==0||Bcnt(bs)+f!==4||F(ap)>1||ap[4]!==0)continue;
 const P=layout(sig,rec,0),S=layout(sig,rec,1),flats=[];
 rec.forEach((r,c)=>r.forEach((a,pl)=>{if(F(a))flats.push({c,pl})}));
 if(flats.length!==2||flats[0].c===flats[1].c)throw Error("flat resources");
 const witnesses={},counts={},passingMatchings={};
 let compatible=false;
 for(const p of P)for(const s of S){
  const w=s.filter(r=>r.length===1);if(w.length!==2)continue;
  // B8 color layout test for F>=2 checks whole-side odd colors<=F,
  // which is automatic for singleton 4B. Retain all such layouts.
  compatible=true;counters.layouts++;
  for(const v of splitVariants(s,flats)){
   counters.variants++;counts[v.kind]=(counts[v.kind]||0)+1;
   if(witnesses[v.kind]&&!all)continue;
   const before=counters.rowPass;const z=scalar2(p,s,v,sig,rec,flats);passingMatchings[v.kind]=(passingMatchings[v.kind]||0)+counters.rowPass-before;if(z&&!witnesses[v.kind])witnesses[v.kind]=z;
  }
 }
 if(compatible){const record={rec,flats,counts,pass:Object.keys(witnesses).sort(),passingMatchings,witnesses};out.push(record);log(record)}
}
if(out.length!==4)throw Error("B8 two-flat inventory mismatch: "+out.length);
log({summary:out.map(x=>({flats:x.flats,pass:x.pass,counts:x.counts})),counters,localStats});return out;
}
if(typeof module!=="undefined"&&module.exports)module.exports={run};
if(typeof require!=="undefined"&&require.main===module){const all=process.argv.includes("--all")||process.argv.includes("--emit");run(x=>console.log(JSON.stringify(x)),all,x=>{if(process.argv.includes("--emit"))console.log(JSON.stringify({candidate:x}))});}
