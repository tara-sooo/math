// Scaled rigorous interval check; node nonalternating_hull_control.mjs
// Data: the existing bilateral true-rim relaxation control, fixed 9bd641d7.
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
const V=[[zero,H],[neg(r),zero],[r,zero]],marks=[[1n,1n],[0n,1n]].map(p=>p.map(x=>frac(x)));
const Y=[[811n,986n],[703n,14n],[944n,19n]].map(p=>p.map(x=>frac(x,1000n)));
const M=[[10754n,-1n],[478n,1n],[-567n,-1n]].map(([t,e])=>{let z=1000000n+t*t,c=frac(1000000n-t*t,z),s=frac(2000n*t,z);return [[c,e==1n?neg(s):s],[s,e==1n?c:neg(c)]]});
const plus=(a,b)=>a.map((v,k)=>add(v,b[k])),minus=(a,b)=>a.map((v,k)=>sub(v,b[k]));
const tr=B=>B[0].map((_,k)=>B.map(row=>row[k]));const dot=(u,v)=>add(mul(u[0],v[0]),mul(u[1],v[1]));
const step=(B,p)=>B.map(row=>dot(row,p)),f=(j,p)=>plus(Y[j],step(M[j],minus(p,V[j]))),g=(j,p)=>plus(V[j],step(tr(M[j]),minus(p,Y[j])));
const slack=([x,y])=>[y,mul(frac(1n,2n),sub(sub(H,y),mul(rt,x))),mul(frac(1n,2n),add(sub(H,y),mul(rt,x)))];
for(const p of marks)assert(slack(g(0,p)).some(v=>v[1]<-D/10n),'slot zero misses both marked corners by more than 1/10');
// Four cyclic normals, weights left unnormalized (strict counterclockwise cross-products).
const dirs=[[2n,1n],[-3n,-1n],[1n,-64n],[4n,-3n]],points=[marks[0],marks[1],Y[1],Y[2]],threshold=[1000n,890n,78n,670n];const rows=[];
for(let k=0;k<4;k++){const u=dirs[k],v=dirs[(k+1)%4];assert(u[0]*v[1]-u[1]*v[0]>0n,'cyclic order');let dir=u.map(x=>frac(x)),loser=k%2?1:2;const bad=V.map(x=>dot(dir,f(loser,x))[1]).reduce(mx);const gap=dot(dir,points[k])[0]-bad;assert(gap>threshold[k]*D/1000n,'strict margin');assert(10000n**2n*gap**2n>16n*(u[0]**2n+u[1]**2n)*D**2n,'positive on perturbed pose');rows.push(gap.toString());}
const report="PASS: four signed support gaps (lower endpoints in 10^-9 units): "+rows.join(" ");
// End is usable both on node and as an independently callable check.
if(typeof console!="undefined") console.log(report);