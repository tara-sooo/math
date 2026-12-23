// Exact directed-bar countercontrol (node). No dissection is claimed.
const D=1000000000n, ds=D*D, assert=(v,msg)=>{if(!v)throw Error(msg)};
function fl(a,b){assert(b>0n,'division');return a>=0n?a/b:-((-a+b-1n)/b)}
function ce(a,b){return -fl(-a,b)} function mx(a,b){return a>b?a:b} function mn(a,b){return a<b?a:b}
function i(a,b=a){return [a,b]} function neg(x){return [-x[1],-x[0]]}
function add(a,b){return [a[0]+b[0],a[1]+b[1]]} function sub(a,b){return add(a,neg(b))}
function mul(a,b){const v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [fl(v.reduce(mn),D),ce(v.reduce(mx),D)]}
function frac(a,b=1n){return [fl(a*D,b),ce(a*D,b)]} const zero=i(0n);
const H=i(1316074000n,1316075000n),r=i(759835000n,759836000n),rt=i(1732050000n,1732051000n);
assert(H[0]**4n<3n*D**4n&&H[1]**4n>3n*D**4n,'altitude');
assert(3n*r[0]**4n<D**4n&&3n*r[1]**4n>D**4n,'half-side');
assert(rt[0]**2n<3n*ds&&rt[1]**2n>3n*ds,'sqrt3');
const p=(a,b,d=1000n)=>[frac(BigInt(a),d),frac(BigInt(b),d)],V=[[zero,H],[neg(r),zero],[r,zero]],Q=[p(0,0),p(1000,0),p(1000,1000),p(0,1000)],edges=[[0,1],[0,3],[1,2]],Y=[p(130,998),p(998,946),p(29,35)],M=[-9598n,-2181n,43024n].map(t=>{let d=1000000n+t*t,c=frac(1000000n-t*t,d),s=frac(2000n*t,d);return [[c,s],[s,neg(c)]]});
const plus=(a,b)=>a.map((x,k)=>add(x,b[k])),minus=(a,b)=>a.map((x,k)=>sub(x,b[k])),scale=(t,a)=>a.map(x=>mul(t,x)),dot=(a,b)=>add(mul(a[0],b[0]),mul(a[1],b[1])),step=(B,p)=>B.map(row=>dot(row,p)),tr=B=>B[0].map((_,k)=>B.map(row=>row[k])),f=(j,p)=>plus(Y[j],step(M[j],minus(p,V[j]))),g=(j,p)=>plus(V[j],step(tr(M[j]),minus(p,Y[j]))),ip=(a,b,t)=>plus(a,scale(t,minus(b,a)));
const cross=(a,b,c)=>{let u=minus(b,a),v=minus(c,a);return sub(mul(u[0],v[1]),mul(u[1],v[0]))};const segCross=(u,v)=>[cross(...u,v[0]),cross(...u,v[1]),cross(...v,u[0]),cross(...v,u[1])].map(x=>x[0]>0n?1:x[1]<0n?-1:0);
const slackS=X=>[X[1],mul(frac(1n,2n),sub(sub(H,X[1]),mul(rt,X[0]))),mul(frac(1n,2n),add(sub(H,X[1]),mul(rt,X[0])))],slackQ=X=>[...X,...X.map(y=>sub(frac(1n),y))];
let rim=100000000000n,sg=100000000000n;function ckS(x){for(const u of slackS(x)){assert(u[0]>0n,'strict source mark');rim=mn(rim,u[0])}}function ckQ(x){for(const u of slackQ(x)){assert(u[0]>0n,'strict target mark');rim=mn(rim,u[0])}}
const bars=edges.map((e,i)=>e.map(j=>g(i,Q[j]))),arms={};for(const pts of bars)for(const x of pts)ckS(x);Y.forEach(ckQ);
for(const [i,j,t] of [[0,1,847],[0,2,254],[1,2,656]]){let a=ip(V[i],V[j],frac(BigInt(t),1000n));for(const [v,w] of [[i,j],[j,i]]){let q=f(v,a);ckQ(q);arms[''+v+w]=[Y[v],q]}}
let sw=p(660,1000),PS=p(-1893,2650,10000n),PT=p(477,443,10000n);for(const i of [1,2])ckS(g(i,sw));for(const i of [0,1,2]){ckQ(f(i,PS));ckS(g(i,PT))}ckS(PS);ckQ(PT);
const terminal={'01':80,'02':24,'10':14,'12':50,'20':72,'21':17};for(const [name,n] of Object.entries(terminal)){let i=+name[0],j=+name[1],P=ip(V[i],V[j],frac(BigInt(n),100n));assert(slackQ(f(j,P)).some(x=>x[1]<0n),'rival strictly misses compulsory prefix '+name);arms[name]=[Y[i],f(i,P)]}
let proper=[];for(const [i,j] of [[0,1],[0,2],[1,2]]){let v=segCross(bars[i],bars[j]);assert(v.every(x=>x!==0),'strict bar orientations');if(v[0]!==v[1]&&v[2]!==v[3])proper.push(''+i+j)}assert(proper.join(',')==='02','exactly one physical bar crossing');
const Btop=bars[2][1],Y0=f(0,Btop);assert(Y0[1][0]>D/10n,'exclusive top corner on forbidden inward tail');for(const [a,b] of [['01','12'],['01','20']]){const u=arms[a],v=arms[b],q=segCross(u,v);assert(q.every(x=>x!==0)&&q[0]!==q[1]&&q[2]!==q[3],'proper transported arm crossing');let ai=+a[0],j=+b[0];let w=V.findIndex((_,k)=>k!==ai&&k!==+a[1]),z=V.findIndex((_,k)=>k!==j&&k!==+b[1]);let d1=cross(...u,f(ai,V[w])),d2=cross(...v,f(j,V[z]));assert((d1[0]>0n&&d2[0]>0n)||(d1[1]<0n&&d2[1]<0n),'equally handed physical source arms');}
const report='PASS: all marked margins >= '+rim.toString()+'e-9; only full-bar pair 02 crosses; its right top endpoint has bottom inward height >= '+Y0[1][0].toString()+'e-9; two forbidden equal-hand arm crossings.';if(typeof console!='undefined')console.log(report);
