// F10 derivative of B9 one-flat-normals.js at fc3d70c65ea3fa60966986fdc36f38b5804092bd, blob 1259f8097eb3a7e1d7aab208513524ee84877cf5.
// Retains B9 necessary filters, adds exact tree linear holonomy, logs first passing
// relaxation witness per inventory (early stop, NOT exhaustive physical list).
// Round 9: exact one-flat octagon trees plus terminal normal/determinant necessary tests.
function run(log){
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

const routeCache=new Map();
function routeOK(p,s,vs,sig,rec,ds,witness){
 // Endpoint demands are ordered pairs of actual vertex IDs in one component.
 const nodes=new Map();
 for(const e of p.concat(s).flat())for(const v of e)nodes.set(v[1],v);
 for(let c=0;c<sig.length;c++){
  const key=k([c,[...nodes.values()].filter(v=>v[0]===c).sort(cmp),rec[c],vs.filter(e=>e.some(v=>v[0]===c)),ds.filter(d=>d[0]===c).sort(cmp)]);
  if(routeCache.has(key)){if(!routeCache.get(key))return false;witness.push(routeCache.get(key));continue}
  const n=[];
  for(const v of nodes.values())if(v[0]===c){
   const sg=v[1][0]==="8"?1:-1,r=v[2],corner=v[1].includes("c"),h=sg===1?1:2;
   n.push([v[1],r+1,sg*(4*r+(corner?h:0)),sg,0])
  }
  for(let j=0;j<2;j++)for(let a=4;a<7;a++)for(let i=0;i<rec[c][j][a];i++){
   const sg=j===0?1:-1;n.push([a===6?"flat:f":'i'+c+'_'+j+'_'+a+'_'+i,a===6?2:3,sg*4,sg,+(a===5)])
  }
  if(sum(n.map(v=>v[1]-2))!==-2||sum(n.map(v=>v[2]))!==0)throw Error("bad inventory graph");
  const mark=[...new Set(vs.flat().filter(v=>v[0]===c&&v[1].startsWith("long:")).map(v=>v[1]))];
  const demands=ds.filter(d=>d[0]===c).map(d=>d.slice(1));
  const seq=n.flatMap((v,i)=>Array(v[1]-1).fill(i));
  let found=false;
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
    return z;
   }
   if(flow(0,-1)!==0||!good)continue;
   const positions=[...n.flatMap((v,i)=>v[0]!=="flat:f"?[[0,i]]:[]),...edges.map((_,i)=>[1,i])];
   for(const pos of product(mark.map(()=>positions))){
    if(pos.length===2&&pos[0][0]===0&&k(pos[0])===k(pos[1]))continue;
    const swaps=pos.length===2&&pos[0][0]===1&&k(pos[0])===k(pos[1])?[false,true]:[false];
    for(const rev of swaps){
     const id=new Map(n.map((v,i)=>[v[0],i]));let N=n.length;const e=[];
     pos.forEach(([typ,i],j)=>{if(typ===0)id.set(mark[j],i);else id.set(mark[j],N++)});
     edges.forEach(([i,j],h)=>{
      let mid=pos.flatMap(([typ,index],l)=>typ===1&&index===h?[id.get(mark[l])]:[]);if(rev)mid.reverse();
      const z=[i,...mid,j];for(let l=1;l<z.length;l++)e.push([z[l-1],z[l]])
     });
     const dd=demands.map(([a,b])=>[id.get(a),id.get(b)]);
     if(dd.some(([a,b])=>a===undefined||b===undefined))throw Error("unlocated endpoint");
     if(dd.some(([a,b])=>a===b))continue;
     const g=Array.from({length:N},()=>[]);e.forEach(([i,j],l)=>{g[i].push([j,l]);g[j].push([i,l])});
     let ok=true;
     // Cut occupancy must be exactly two for each edge, including inserted marks.
     e.forEach(([u,v],l)=>{
      if(!ok)return;const seen=new Set([u]),stack=[u];
      while(stack.length){const i=stack.pop();for(const [j,h] of g[i])if(h!==l&&!seen.has(j)){seen.add(j);stack.push(j)}}
      const ct=dd.filter(([a,b])=>seen.has(a)!==seen.has(b)).length;
      if(ct!==2)ok=false;
     });
     if(ok){found={color:c,nodes:n,edges:e,marks:[...id],demands:dd};break}
    }if(found)break;
   }if(found)break;
  }
  routeCache.set(key,found);if(!found)return false;witness.push(found)
 }
 return true
}


// F10 additional necessary test. H on a full ED pair must be the SAME
// actual affine word linear part along both endpoint traces. In a VD tree,
// H_uv = G_v G_u^-1 for vertex potentials. Hence demand cycles must have
// identity linear holonomy, not merely two traversals per tree edge.
// Angle units pi/4, variables theta_S, theta_L, source frame fixed.
// Modulo 8 equations solved exactly with bounded integer coefficients.
function potentialOK(links) {
 const adj=new Map(),mod=x=>(x%8+8)%8;
 const plus=(a,b)=>a.map((v,i)=>v+b[i]),mul=(a,c)=>a.map(v=>v*c);
 for(const [color,u,v,x,a,y,b,d,e] of links){
  if(color>=4)continue; // don't impose tree potential on ordinary pure cycles
  const w=[b+e-d*a,+(y===1)-d*+(x===1),+(y===2)-d*+(x===2)];
  const U=color+":"+u,V=color+":"+v;
  if(!adj.has(U))adj.set(U,[]);if(!adj.has(V))adj.set(V,[]);
  adj.get(U).push([V,d,w]);adj.get(V).push([U,d,mul(w,-d)]);
 }
 const pot=new Map(),eq=[];
 for(const x of adj.keys())if(!pot.has(x)){
  pot.set(x,[1,[0,0,0]]);const todo=[x];
  while(todo.length){const u=todo.pop(),[s,p]=pot.get(u);
   for(const [v,d,w] of adj.get(u)){
    const t=s*d,q=plus(mul(p,d),w);
    if(!pot.has(v)){pot.set(v,[t,q]);todo.push(v)}
    else {const [ss,pp]=pot.get(v);if(ss!==t)return false;const a=plus(q,mul(pp,-1));if(a[1]||a[2])eq.push(a);else if(mod(a[0]))return false}
   }
  }
 }
 // At most 2 angle variables. Represent angles in [0,8] using periodicity.
 if(!eq.length)return true;
 if(eq.some(t=>t.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>1024)))throw Error("angle coefficient bound");
 const A=eq[0],B=eq.find(t=>A[1]*t[2]-A[2]*t[1]!==0);
 const span=t=>{const lo=t[0]+8*(Math.min(0,t[1])+Math.min(0,t[2])),hi=t[0]+8*(Math.max(0,t[1])+Math.max(0,t[2]));return Array.from({length:Math.floor(hi/8)-Math.ceil(lo/8)+1},(_,j)=>j+Math.ceil(lo/8))};
 if(!B){
  for(const k of span(A)){const den=BigInt(A[1]||A[2]),num=BigInt(8*k-A[0]),i=A[1]?1:2;if(eq.every(t=>(BigInt(t[0])*den+BigInt(t[i])*num)%(8n*den)===0n))return true}return false
 }
 const det=BigInt(A[1]*B[2]-A[2]*B[1]);
 for(const k of span(A))for(const l of span(B)){
  const m=8*k-A[0],n=8*l-B[0],x=BigInt(m*B[2]-n*A[2]),y=BigInt(A[1]*n-B[1]*m);
  if(eq.every(t=>(BigInt(t[0])*det+BigInt(t[1])*x+BigInt(t[2])*y)%(8n*det)===0n))return true
 }
 return false
}

function normalOK(ns){
 // All-same-sign maps (including infinite preserving groups with torsion).
 if(ns.every(x=>x[4]===1))return true;
 // Frames transported along actual terminal paths. A same-placement path
 // has eta=-1; the eta correction is not an assumed group element.
 const sg=Array(3).fill(0),off=Array(3).fill(0),co=Array(3).fill(-1);
 const mod=x=>(x%8+8)%8;
 for(let i=0;i<3;i++)if(!sg[i]){
  sg[i]=1;co[i]=i;
  let changed=true;
  while(changed){
   changed=false;
   for(const [x,a,y,b,d,e] of ns.concat(ns.map(([x,a,y,b,d,e])=>[y,b,x,a,d,e]))){
    if(sg[x]&&!sg[y]){
     sg[y]=sg[x]*d;off[y]=mod(off[x]+sg[x]*a+e-sg[y]*b);co[y]=i;changed=true
    }
   }
  }
 }
 const rel=ns.map(([x,a,y,b,d,e])=>[co[x],mod(off[x]+sg[x]*a),mod(off[y]+sg[y]*b+e),sg[x]*sg[y]*d]);
 // C38: mixed finite nonidentity rotation and rational-axis reflection
 // in the source frame imply a totally real field, impossible for n=8.
 const finite=rel.every(([c,a,b,d])=>c!==0||d===1);
 if(finite)return true;
 // Mixed infinite cyclic preserving subgroup, or identity rotation:
 // rational-angle preserving element must be identity, and rational-axis
 // reversing elements in one frame must be a single common reflection.
 if(rel.some(([c,a,b,d])=>d===1&&a!==b))return false;
 for(let i=0;i<3;i++)if(new Set(rel.filter(([c,a,b,d])=>c===i&&d===-1).map(([c,a,b,d])=>mod(a+b))).size>1)return false;
 return true;
}

function scalar(p,s,vs,treeLimit,sig,rec){
 const flatPlace=rec.some(r=>F(r[0]))?0:1;
 const pl=r=>r<8?0:r<12?1:flatPlace;
 const cls=r=>r<8?0:r<12?1:2;
 const angle=(r,z)=>r<8?r:r<12?2*(r-8):z===1?0:4;
 // exact integer elimination by cross-multiplication; RHS represented by (coefficient of b, constant).
 const terms=[];
 for(let i=0;i<12;i++){const r=i<8?p[i]:s[i-8];for(const c of r)terms.push([colorOf(c),i,1,r.length===1?(i<8?"b":"1"):"?",c])}
 vs.forEach((c,i)=>terms.push([colorOf(c),12,i===0?1:-1,"?",c]));
 const colors=[...new Set(terms.map(x=>x[0]))].sort();
 function* match(g){if(!g.length){yield [];return}const [r,z,l,e]=g[0];for(let j=1;j<g.length;j++){const [s,w,m,h]=g[j];const allowed=[h,[h[1],h[0]]].filter(a=>e.every((v,i)=>v[0]===a[i][0]&&(v[0]>=treeLimit||v[1]!==a[i][1])));if(!allowed.length)continue;if(l!=="?"&&m!=="?"&&l!==m)continue;if((l==="1"&&s<12&&m!=="1")||(m==="1"&&r<12&&l!=="1"))continue;for(const a of allowed)for(const rest of match(g.slice(1,j).concat(g.slice(j+1))))yield [{col:[[r,z],[s,w]],ds:e.map((v,i)=>[v[0],...([v[1],a[i][1]].sort())]),norm:[cls(r),angle(r,z),cls(s),angle(s,w),(pl(r)===pl(s)?-1:1)*(a===h?1:-1),pl(r)===pl(s)?4:0],links:e.map((v,i)=>[v[0],v[1],a[i][1],cls(r),angle(r,z),cls(s),angle(s,w),(pl(r)===pl(s)?-1:1)*(a===h?1:-1),pl(r)===pl(s)?4:0])},...rest]}}
 const groups=colors.map(c=>{const unique=new Map();for(const a of match(terms.filter(x=>x[0]===c).map(x=>x.slice(1)))){const rows=a.map(c=>c.col.sort(cmp)).sort(cmp),ds=a.flatMap(c=>c.ds).sort(cmp);const ns=a.map(c=>c.norm).sort(cmp);const links=a.flatMap(c=>c.links).sort(cmp);unique.set(k([rows,ds,ns,links]),{rows,ds,ns,links})}return [...unique.values()]});
 const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){const c=a%b;a=b;b=c}return a};
 function feasible(cols){
  const N=cols.length,mat=Array.from({length:13},(_,i)=>[...Array(N).fill(0n),BigInt(i<8),BigInt(8<=i&&i<12)]);
  cols.forEach((c,j)=>c.forEach(([r,z])=>mat[r][j]+=BigInt(z)));
  let row=0;const piv=[];
  for(let j=0;j<N;j++){
   let i=mat.findIndex((r,l)=>l>=row&&r[j]!==0n);if(i<0)continue;
   [mat[i],mat[row]]=[mat[row],mat[i]];const a=mat[row][j];
   for(let l=0;l<13;l++)if(l!==row&&mat[l][j]){
    const b=mat[l][j],g=gcd(a,b);let r=mat[l].map((x,h)=>x*(a/g)-mat[row][h]*(b/g));const d=r.reduce(gcd,0n);if(d)r=r.map(x=>x/d);
    mat[l]=r;
   }
   piv.push(j);row++
  }
  for(let i=row;i<13;i++)if(mat[i][N]||mat[i][N+1])return false;
  for(let i=0;i<piv.length;i++){
   const j=piv[i],r=mat[i];if(r.slice(0,N).every((x,h)=>h===j||x===0n)){
    const sg=r[j]>0n?1n:-1n,a=r[N]*sg,b=r[N+1]*sg;
    function exact(p,q){if(p===0n)return q>0n?1:q<0n?-1:0;if(p<0n)return -exact(-p,-q);if(q>=0n)return 1;const z=p**4n-4n*p*p*q*q-4n*q**4n;return z>0n?1:z<0n?-1:0}
    if(exact(a,b)<=0)return false
   }
  }return true
 }
 for(const cs of product(groups)){const witness=[];if(potentialOK(cs.flatMap(c=>c.links))&&normalOK(cs.flatMap(c=>c.ns))&&feasible(cs.flatMap(c=>c.rows))&&routeOK(p,s,vs,sig,rec,cs.flatMap(c=>c.ds),witness)){log({kind:'first_necessary_witness',p,s,vs,rec,rows:cs.flatMap(c=>c.rows),demands:cs.flatMap(c=>c.ds),norms:cs.flatMap(c=>c.ns),links:cs.flatMap(c=>c.links),routes:witness});return true}}return false
}
const results={};let tested=0;
for(const [name,sig] of [["ABBC",[A,B,B,C]],["BBBB",[B,B,B,B]]]){
 let prior=0,pass=0;
 for(const rec of product(sig.map(opts))){
  if(rec.some((r,i)=>i>0&&k(sig[i])===k(sig[i-1])&&cmp(rec[i-1],r)>0))continue;
  const ap=tot(rec.map(r=>r[0])),bs=tot(rec.map(r=>r[1])),f=F(ap)+F(bs);
  if(f!==1||J(ap)<2||J(bs)<2||!Bcnt(bs)||bs[0]+2*bs[1]>2||4+split(bs)>2*J(bs)||cc(bs)-cc(ap)!==4)continue;
  if(8+split(ap)>4*J(ap)||8+ap[0]+2*ap[1]>12||Bcnt(ap)!==0||Bcnt(bs)+f!==4||F(ap)>1)continue;
  if(name==="ABBC"&&F(ap)!==1||name==="BBBB"&&ap[4]!==0)continue;
  const P=layout(sig,rec,0),S=layout(sig,rec,1),fi=rec.findIndex(r=>F(r[0])+F(r[1]));
  let compatible=false,good=false,ct=0;
  for(const p of P)for(const s of S){
   const w=cnt(s.filter(r=>r.length===1).flat().map(colorOf));if(!w.size)continue;
   const odd=[...w].filter(([c,v])=>v%2).map(x=>x[0]);if(odd.length>1)continue;
   for(const [x,y] of comb(sig.length+2,2)){
    const X=[x,"long:x"],Y=[y,"long:y"],F=[fi,"flat:f"],vs=[[X,Y],[F,X],[Y,F]];
    if(!odd.every(c=>vs.map(colorOf).includes(c))||!even([...p.flat(),...s.flat(),...vs].map(colorOf)))continue;
    compatible=true;ct++;
    if(!good){tested++;if(scalar(p,s,vs,sig.length,sig,rec))good=true}
   }
  }
  if(compatible){prior++;if(good)pass++;log({name,rec,compatible:ct,pass:good})}
 }
 results[name]={prior,pass}
}
log({results,tested,routeCache:routeCache.size});
if(results.ABBC.prior!==1||results.BBBB.prior!==4)throw Error("B8 profile count mismatch");
return results
}
run(x=>console.log(JSON.stringify(x)));
