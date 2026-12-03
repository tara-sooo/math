// Round 9: add actual exterior endpoint identities and forbid tree self-return.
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
   const rows=c.map(([z],i)=>[[z,`${n}c${i}`]]);os.forEach(([z],i)=>rows[idx[i]].push([z,`${n}r${i}`]));rows.forEach((r,i)=>r.push([c[(i+1)%n][0],`${n}c${(i+1)%n}`]));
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
const sign=(p,q)=>{if(!p)return Math.sign(q);if(p<0)return -sign(-p,-q);if(q>=0)return 1;return Math.sign(p**4-4*p*p*q*q-4*q**4)};
function scalar(p,s,vs,treeLimit){
 // exact integer elimination by cross-multiplication; RHS represented by (coefficient of b, constant).
 const terms=[];
 for(let i=0;i<12;i++){const r=i<8?p[i]:s[i-8];for(const c of r)terms.push([colorOf(c),i,1,r.length===1?(i<8?"b":"1"):"?",c])}
 vs.forEach((c,i)=>terms.push([colorOf(c),12,i===0?1:-1,"?",c]));
 const colors=[...new Set(terms.map(x=>x[0]))].sort();
 function* match(g){if(!g.length){yield [];return}const [r,z,l,e]=g[0];for(let j=1;j<g.length;j++){const [s,w,m,h]=g[j];const allowed=[h,[h[1],h[0]]].some(a=>e.every((v,i)=>v[0]===a[i][0]&&(v[0]>=treeLimit||v[1]!==a[i][1])));if(!allowed)continue;if(l!=="?"&&m!=="?"&&l!==m)continue;if((l==="1"&&s<12&&m!=="1")||(m==="1"&&r<12&&l!=="1"))continue;for(const rest of match(g.slice(1,j).concat(g.slice(j+1))))yield [[[r,z],[s,w]],...rest]}}
 const groups=colors.map(c=>{const unique=new Map();for(const a of match(terms.filter(x=>x[0]===c).map(x=>x.slice(1)))){const rows=a.map(c=>c.sort(cmp)).sort(cmp);unique.set(k(rows),rows)}return [...unique.values()]});
 const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){const c=a%b;a=b;b=c}return a};
 function feasible(cols){
  const N=cols.length,mat=Array.from({length:13},(_,i)=>[...Array(N).fill(0),+(i<8),+(8<=i&&i<12)]);
  cols.forEach((c,j)=>c.forEach(([r,z])=>mat[r][j]+=z));
  let row=0;const piv=[];
  for(let j=0;j<N;j++){
   let i=mat.findIndex((r,l)=>l>=row&&r[j]!==0);if(i<0)continue;
   [mat[i],mat[row]]=[mat[row],mat[i]];const a=mat[row][j];
   for(let l=0;l<13;l++)if(l!==row&&mat[l][j]){
    const b=mat[l][j],g=gcd(a,b);let r=mat[l].map((x,h)=>x*(a/g)-mat[row][h]*(b/g));const d=r.reduce(gcd,0);if(d)r=r.map(x=>x/d);
    if(r.some(x=>!Number.isSafeInteger(x)))throw Error("overflow");mat[l]=r;
   }
   piv.push(j);row++
  }
  for(let i=row;i<13;i++)if(mat[i][N]||mat[i][N+1])return false;
  for(let i=0;i<piv.length;i++){
   const j=piv[i],r=mat[i];if(r.slice(0,N).every((x,h)=>h===j||x===0)){
    // All integer values are bounded in the small row system. BigInt avoids sign overflow.
    const a=BigInt(r[N])*BigInt(Math.sign(r[j])),b=BigInt(r[N+1])*BigInt(Math.sign(r[j]));
    function exact(p,q){if(p===0n)return q>0n?1:q<0n?-1:0;if(p<0n)return -exact(-p,-q);if(q>=0n)return 1;const z=p**4n-4n*p*p*q*q-4n*q**4n;return z>0n?1:z<0n?-1:0}
    if(exact(a,b)<=0)return false
   }
  }return true
 }
 for(const cs of product(groups))if(feasible(cs.flat()))return true;return false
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
    if(!good){tested++;if(scalar(p,s,vs,sig.length))good=true}
   }
  }
  if(compatible){prior++;if(good)pass++;log({name,rec,compatible:ct,pass:good})}
 }
 results[name]={prior,pass}
}
log({results,tested});
if(results.ABBC.prior!==1||results.BBBB.prior!==4)throw Error("B8 profile count mismatch");
return results
}
run(x=>console.log(JSON.stringify(x)));
