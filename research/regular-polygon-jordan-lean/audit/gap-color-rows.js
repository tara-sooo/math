'use strict';
/* Independent proof audit. No symmetry reduction; no interval-pair orientation choices; not a Lean proof. */
function tables(m,n,cap=8){
 const opts=[];
 for(let r=0;r<=m;r++)for(let v=0;v<=n;v++){if(!r&&!v)continue;let diff=2*r*n-2*v*m;if(diff%(m*n))continue;let d=diff/(m*n),w=(r+v-d)&1;let bc=Math.max(r+v+w-2,Math.abs(d));opts.push({r,v,d,w,bc})}
 const sols=[];function go(tr,tv,idx,budget,a){if(!tr&&!tv){for(let i=-1;i<a.length;i++){
 let alloc=i<0?4:Math.max(a[i].r+a[i].v+a[i].w+2,Math.abs(a[i].d))-a[i].bc;
 if(alloc<=budget)sols.push({rows:a.map(x=>[x.r,x.v]),neg:i,left:budget-alloc});}return;}
 for(let j=idx;j<opts.length;j++){const o=opts[j];if(o.r<=tr&&o.v<=tv&&o.bc<=budget)go(tr-o.r,tv-o.v,j,budget-o.bc,a.concat(o));}}go(m,n,0,cap,[]);return sols;}
function colorAudit(m,n,sol){
 let counts={globalSpecs:0,layoutCount:0,styleCount:0,parityCount:0,lengthPairs:0,crossOK:0,bipartiteOK:0,connOK:0,snapshot:null};let S=new Map();for(let l of sol){let a=l.rows.map(([r,v],i)=>[r,v,(r+v-Math.round(2*r/m-2*v/n))&1,i===l.neg?1:0]); if(l.neg<0)a.push([0,0,2,1]);a.sort((x,y)=>x.join(',').localeCompare(y.join(',')));S.set(JSON.stringify(a),a);}counts.globalSpecs=S.size;
 function comps(len,w,pr,ar){if(len===1){ar.push(pr.concat(w));return}for(let j=0;j<=w;j++)comps(len-1,w-j,pr.concat(j),ar);}
 function canon(a){let s=a.join(''),b=a.slice();for(let z=0;z<2;z++){for(let i=0;i<a.length;i++){if(b.join('')<s)return false;b.push(b.shift());}b.reverse();}return true;}
 for(const cells of S.values()){const C=cells.length,W=cells.reduce((s,c)=>s+c[2],0),K=m+n+W,neg=cells.findIndex(c=>c[3]); for(let w1=0;w1<=W;w1++){let X=[],Y=[];comps(m,w1,[],X);comps(n,W-w1,[],Y);for(const x of X)for(const y of Y){const ds=x.concat(y);
 const left=x.reduce((s,z)=>s+z+1,0),row=[],ty=[],nxt=[],prev=[];for(let j=0;j<m+n;j++)for(let k=0;k<=ds[j];k++){row.push(j);ty.push(k?2:j<m?0:1);}for(let i=0;i<K;i++){nxt[i]=i+1===left?0:i+1===K?left:i+1;prev[nxt[i]]=i;}
 let color=Array(K).fill(-1),buff=cells.map(q=>q.slice(0,3));counts.layoutCount++;
 function go(i){if(i<K){let tp=ty[i];for(let u=0;u<C;u++)if(buff[u][tp]>0){buff[u][tp]--;color[i]=u;go(i+1);buff[u][tp]++;}return;}
 counts.styleCount++;let types=Array.from({length:C*C},()=>[]);for(let i=0;i<K;i++){let u=color[i],v=color[nxt[i]];let z=Math.min(u,v)*C+Math.max(u,v);types[z].push(i);}if(types.some(q=>q.length%2))return;counts.parityCount++;
 function ok(i,j){let u=row[i],v=row[j];if(!ds[u]&&u<m)return v<m&&!ds[v];if(!ds[v]&&v<m)return u<m&&!ds[u];if(!ds[u]&&u>=m)return v<m||!ds[v];if(!ds[v]&&v>=m)return u<m||!ds[u];return true;}
 let pairs=[];
 function st(a,ss){if(a===types.length){counts.lengthPairs++;let cross=pairs.some(([i,j])=>(i<left)!==(j<left)),LGap=cells[neg][0]>0||color.slice(0,left).includes(neg),RGap=color.slice(left).includes(neg);if(!cross&&!(LGap&&RGap))return;counts.crossOK++;let adj=ds.map(()=>[]);for(let [i,j] of pairs){adj[row[i]].push(row[j]);adj[row[j]].push(row[i]);}
 let ratio='';let sign=ds.map(()=>0);for(let z=0;z<ds.length;z++)if(!sign[z]){let stack=[z],a=0,b=0,bip=true;sign[z]=1;while(stack.length){let t=stack.pop();if(t<m)a+=sign[t];else b+=sign[t];for(let u of adj[t])if(!sign[u]){sign[u]=-sign[t];stack.push(u)}else if(sign[t]===sign[u])bip=false;} if(bip&&(a||b)){if(a*b>=0)return;let u=Math.abs(b),v=Math.abs(a);function gcd(i,j){while(j){let k=i%j;i=j;j=k;}return i;}let t=gcd(u,v),r=u/t+'/'+v/t;if(ratio&&r!==ratio)return;ratio=r;}}counts.bipartiteOK++;
 const par=Array.from({length:K},(_,i)=>i);function rt(q){while(q!==par[q])q=par[q];return q;}function join(q,r){if(color[q]===color[r])par[rt(q)]=rt(r);}for(let [i,j] of pairs){for(let x of [i,nxt[i]])for(let y of [j,nxt[j]])join(x,y);}let seen=Array(C).fill(-1);for(let i=0;i<K;i++){let v=color[i];if(v===neg)continue;let r=rt(i);if(seen[v]<0)seen[v]=r;else if(seen[v]!==r)return;}counts.connOK++;const q=ratio||'unconstrained';counts[q]=(counts[q]||0)+1;if(!counts.snapshot)counts.snapshot={cells,x,y,color:color.slice(),pairs:pairs.slice()};return;}
 const oo=ss===null?types[a]:ss;if(!oo.length){st(a+1,null);return;}const i=oo[0];for(let z=1;z<oo.length;z++){const j=oo[z];pairs.push([i,j]);st(a,oo.slice(1,z).concat(oo.slice(z+1)));pairs.pop();}}
 st(0,null);}
 go(0);}}}return counts;}
for (const [m,n] of [[3,4],[3,6],[4,6]]) { const z=colorAudit(m,n,tables(m,n)); delete z.snapshot; const pass = z.connOK === (z['1/1']||0) + (z['2/1']||0) && (m===3 || z.connOK===0); console.log(JSON.stringify({m,n,...z,pass})); if(!pass) process.exitCode=1; }
