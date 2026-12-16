const text=x=>console.log(JSON.stringify(x));


const Q=1n<<55n, z=x=>[BigInt(x)*Q,BigInt(x)*Q];
const fl=(x,y)=>x>=0n?x/y:-((-x+y-1n)/y),ce=(x,y)=>-fl(-x,y);
const add=([a,b],[c,d])=>[a+c,b+d],neg=([a,b])=>[-b,-a],sub=(a,b)=>add(a,neg(b));
const rat=(x,y)=>[fl(BigInt(x)*Q,BigInt(y)),ce(BigInt(x)*Q,BigInt(y))];
const mul=([a,b],[c,d])=>{let v=[a*c,a*d,b*c,b*d].sort((i,j)=>i<j?-1:i>j?1:0);return [fl(v[0],Q),ce(v[3],Q)]};
const root=f=>{function R(n){let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}return [R(f[0]*Q),R(f[1]*Q)+1n]};
const R3=root(z(3)),h=mul(root(R3),rat(1,4));
const v=[[rat(-1,2),mul(R3,rat(-1,6))],[rat(1,2),mul(R3,rat(-1,6))],[z(0),mul(R3,rat(1,3))]],w=[[neg(h),neg(h)],[h,neg(h)],[h,h],[neg(h),h]];
const mid=(a,b)=>[mul(add(a[0],b[0]),rat(1,2)),mul(add(a[1],b[1]),rat(1,2))];
const ht=v.map(([x,y],i)=>{let [u,b]=v[(i+1)%3];let a=sub(b,y),c=sub(x,u);return [a,c,add(mul(a,x),mul(c,y))]});
function verify(X,rev=false){
const pars=X.map(([a,x,y],i)=>{const d=100000000+a*a;return [rat(100000000-a*a,d), rat(20000*a,d),rat(x,10000),rat(y,10000),rev&&i===2]});
function f(p,i,inv){
 const [C,S,x,y,H]=pars[i]; if(!inv){let [a,b]=p;if(H)b=neg(b);return [add(sub(mul(C,a),mul(S,b)),x),add(add(mul(S,a),mul(C,b)),y)]}
 const a=sub(p[0],x),b=sub(p[1],y);let yy=sub(mul(C,b),mul(S,a));return [add(mul(C,a),mul(S,b)),H?neg(yy):yy];
}
function quals(p,inv){let m=0;for(let i=0;i<3;i++){
 const [x,y]=f(p,i,inv);
 if(inv?ht.every(([u,v,k])=>add(mul(x,u),mul(y,v))[1]<k[0]):[x,y].every(([a,b])=>a> -h[0]&&b<h[0]))m|=1<<i;
 }return m;
}
for(let inv of [false,true]){
 let todo=(inv?[[w[0],w[1],w[2]],[w[0],w[2],w[3]]]:[v]).map(q=>[0,q.map(p=>[p,quals(p,inv)])]),n=0,md=0;
 while(todo.length){let [d,[a,b,c]]=todo.pop();md=Math.max(md,d);n++;if(a[1]&b[1]&c[1])continue;
 if((!a[1]||!b[1]||!c[1])||d>18){text({fail:inv,n,d,coord:[a,b,c].map(([p,k])=>[p.map(u=>Number(u[0])/Number(Q)),k])});return false;}
 let E=[mid(a[0],b[0]),mid(b[0],c[0]),mid(c[0],a[0])].map(p=>[p,quals(p,inv)]);let [x,y,z]=E;
 todo.push([d+1,[a,x,z]],[d+1,[x,b,y]],[d+1,[y,c,z]],[d+1,E]);}
 text({inv,n,md});
}
return true;
}

const CAND=[[610,1602,1786],[199,-2087,-62],[-1172,986,-2582]];
if(!verify(CAND)) throw Error("solid cover failed");
const ang=a=>[rat(100000000-a*a,100000000+a*a),rat(20000*a,100000000+a*a)];
const cs=CAND.map(([a])=>ang(a)),t=CAND.map(([_,x,y])=>[rat(x,10000),rat(y,10000)]);
function approx(x){return x.map(q=>q.map(t=>Number(t)/Number(Q)));}
const rot=([C,S],[x,y])=>[sub(mul(C,x),mul(S,y)),add(mul(S,x),mul(C,y))];
const vec=(f,a,b)=>[f(a[0],b[0]),f(a[1],b[1])];
const ci=([C,S])=>[C,neg(S)];
const forward=(p,i)=>vec(add,rot(cs[i],p),t[i]);
const back=(p,i)=>rot(ci(cs[i]),vec(sub,p,t[i]));
const q=[rat(1,100),rat(-8,100)];
const inTri=([x,y])=>ht.every(([a,b,k])=>add(mul(a,x),mul(b,y))[1]+rat(1,100)[1]<k[0]);
const outSq=xy=>xy.some(([l,u])=>l>h[1]+rat(1,100)[1]||u< -h[1]-rat(1,100)[1]);
const inSq=xy=>xy.every(([l,u])=>l> -h[0]+rat(1,100)[1]&&u<h[0]-rat(1,100)[1]);
const disjoint=(p,r)=>p.some(([l,u],i)=>u+rat(2,100)[1]<r[i][0]||r[i][1]+rat(2,100)[1]<l);
const yy=[];
for(let i=0;i<3;i++){let p=back(q,i);if(inTri(p)&&[0,1,2].every(j=>j===i||outSq(forward(p,j)))) yy.push([i,p]);}
if(!inSq(q)||yy.length<2||!disjoint(yy[0][1],yy[1][1]))throw Error("Hall witness failed");
text({hallLabels:yy.map(([i])=>i), hallPreimages:yy.map(([i,p])=>approx(p))});
const A=rot(ci(cs[0]),cs[1]), B=rot(ci(cs[0]),cs[2]);
if([0,1,2,3,4].some(k=>{let r=rat(k-2,2);return !(A[0][1]<r[0]||A[0][0]>r[1])})) throw Error("infinite angle not certified");
const a=rot(ci(cs[0]),vec(sub,t[1],t[0])), b=rot(ci(cs[0]),vec(sub,t[2],t[0]));
// Distinct translation parts of AB and BA imply a nonzero translation commutator.
const delta=vec(sub,vec(add,a,rot(A,b)),vec(add,b,rot(B,a)));
if(!delta.some(([l,u])=>l>0n||u<0n))throw Error("nonzero translation not certified");
text({cosRelative01:approx([A[0]]),abMinusBa:approx(delta)});
