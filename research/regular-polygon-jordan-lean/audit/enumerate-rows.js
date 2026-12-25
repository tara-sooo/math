'use strict';
/* Independent finite research replay, not a trusted premise or a Lean proof. */
function tables(m,n,cap=8){
 const opts=[];
 for(let r=0;r<=m;r++)for(let v=0;v<=n;v++){if(!r&&!v)continue;let diff=2*r*n-2*v*m;if(diff%(m*n))continue;let d=diff/(m*n),w=(r+v-d)&1;let bc=Math.max(r+v+w-2,Math.abs(d));opts.push({r,v,d,w,bc})}
 const sols=[];function go(tr,tv,idx,budget,a){if(!tr&&!tv){for(let i=-1;i<a.length;i++){
 let alloc=i<0?4:Math.max(a[i].r+a[i].v+a[i].w+2,Math.abs(a[i].d))-a[i].bc;
 if(alloc<=budget)sols.push({rows:a.map(x=>[x.r,x.v]),neg:i,left:budget-alloc});}return;}
 for(let j=idx;j<opts.length;j++){const o=opts[j];if(o.r<=tr&&o.v<=tv&&o.bc<=budget)go(tr-o.r,tv-o.v,j,budget-o.bc,a.concat(o));}}go(m,n,0,cap,[]);return sols;}
function checkRow3(m,n,sol) {
 let stats={totalCompositions:0,layouts:0,matchings:0,orientations:0,bad:0,first:null},by=new Map();
 const S={};for(let sl of sol){const specs=sl.rows.map(([r,v])=>{const d=2*r/m-2*v/n,w=(r+v-Math.round(d))&1;return {r,v,w,neg:false}});
 if(sl.neg===-1)specs.push({r:0,v:0,w:2,neg:true});else specs[sl.neg].neg=true;
 const key=specs.map(z=>[z.r,z.v,z.w,z.neg?1:0].join(',')).sort().join('|'),W=specs.reduce((s,p)=>s+p.w,0);
 if(!S[W])S[W]=new Map();S[W].set(key,specs);}
 function comp(j,w,a,out){if(j===1){out.push(a.concat(w));return}for(let q=0;q<=w;q++)comp(j-1,w-q,a.concat(q),out);}
 function canon(a){let k=a.join(''),b=a.slice();for(let z=0;z<2;z++){for(let i=0;i<a.length;i++){const k2=b.join('');if(k2<k)return false;b.push(b.shift());}b.reverse();}return true;}
 for(let ww in S){const W=+ww, cand=Array.from(S[W].values()),K=m+n+W;let match=Array(K).fill(-1); for(let ws=0;ws<=W;ws++){let A=[],B=[];comp(m,ws,[],A);comp(n,W-ws,[],B);A=A.filter(canon);B=B.filter(canon);for(const a of A)for(const b of B){stats.totalCompositions++; if(a.filter(q=>q===0).length%2)continue;
 let row=[],idx=[],tips=[],nxt=[],tag=[],gapTag=[],starts=[],ds=a.concat(b);for(let j=0;j<ds.length;j++){starts[j]=row.length;for(let h=0;h<=ds[j];h++){row.push(j);idx.push(h);tips.push(!h);tag.push(j<m?0:1);gapTag.push(j<m?0:1);}}
 let k=m+ws;for(let i=0;i<K;i++)nxt[i]=(i+1===k?0:i+1===K?k:i+1);stats.layouts++;
 function ok(i,j){let x=row[i],y=row[j];if(!ds[x]&&x<m)return y<m&&!ds[y];if(!ds[y]&&y<m)return x<m&&!ds[x];if(!ds[x]&&x>=m)return y<m||!ds[y];if(!ds[y]&&y>=m)return x<m||!ds[x];return true;}
 function dfs(left, pairs){if(left.length){const i=left[0];for(let h=1;h<left.length;h++){let j=left[h];if(ok(i,j))dfs(left.slice(1,h).concat(left.slice(h+1)),pairs.concat([[i,j]]));}return;}
 // signed full row count test on bipartite components
 let adj=ds.map(x=>[]),cross=false;for(let [i,j] of pairs){const x=row[i],y=row[j];adj[x].push(y);adj[y].push(x);if((x<m)!==(y<m))cross=true;}
 const color=ds.map(()=>0);for(let j=0;j<ds.length;j++){if(color[j])continue;let stack=[j],u=0,v=0,bip=true;color[j]=1;while(stack.length){const z=stack.pop();if(z<m)u+=color[z];else v+=color[z];for(let y of adj[z])if(!color[y]){color[y]=-color[z];stack.push(y)}else if(color[y]===color[z])bip=false;}
 if(bip&&(u||v))return;}
 stats.matchings++;
 function ori(h,D){if(h<pairs.length){let [i,j]=pairs[h];for(let rev=0;rev<2;rev++){let par=D.slice();function root(x){while(x!==par[x])x=par[x];return x;}if(!rev){par[root(i)]=root(j);par[root(nxt[i])]=root(nxt[j]);}else{par[root(i)]=root(nxt[j]);par[root(nxt[i])]=root(j);}ori(h+1,par);}return;}
 stats.orientations++;
 function rt(x){while(x!==D[x])x=D[x];return x;}const cMap=new Map();for(let i=0;i<K;i++){const z=rt(i);if(!cMap.has(z))cMap.set(z,[0,0,0,0,0]);let c=cMap.get(z);if(tips[i])c[tag[i]]++;else c[2]++;c[3+tag[i]]++;}
 const circuits=Array.from(cMap.values());for(const cs of cand){const neg=cs.find(p=>p.neg),disks=cs.filter(p=>!p.neg);if(circuits.length<cs.length||circuits.length>cs.length+2)continue;
 function assign(q,rem){if(q<disks.length){let s=disks[q];for(let i=0;i<rem.length;i++){const t=rem[i];if(t[0]===s.r&&t[1]===s.v&&t[2]===s.w&&assign(q+1,rem.slice(0,i).concat(rem.slice(i+1))))return true;}return false;}
 return cross||(rem.some(t=>t[3])&&rem.some(t=>t[4]));}
 if(assign(0,circuits)){stats.bad++;if(!stats.first)stats.first={a,b,pairs,cs,circuits,cross};break;}}}
 ori(0,Array.from({length:K},(_,i)=>i));}
 dfs(Array.from({length:K},(_,i)=>i),[]);}
 }}return stats;
}
for (const [m,n] of [[3,4],[3,6],[4,6]]) { const t=Date.now(), z=checkRow3(m,n,tables(m,n)); console.log(JSON.stringify({m,n,...z,msec:Date.now()-t})); if(z.bad) process.exitCode=1; }
