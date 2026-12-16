const text=x=>console.log(JSON.stringify(x));

const Q=1n<<55n, z=x=>[BigInt(x)*Q,BigInt(x)*Q];
const fl=(x,y)=>x>=0n?x/y:-((-x+y-1n)/y),ce=(x,y)=>-fl(-x,y);
const add=([a,b],[c,d])=>[a+c,b+d],neg=([a,b])=>[-b,-a],sub=(a,b)=>add(a,neg(b));
const rat=(x,y)=>[fl(BigInt(x)*Q,BigInt(y)),ce(BigInt(x)*Q,BigInt(y))];
const mul=([a,b],[c,d])=>{let v=[a*c,a*d,b*c,b*d].sort((i,j)=>i<j?-1:i>j?1:0);return [fl(v[0],Q),ce(v[3],Q)]};
const root=f=>{function R(n){let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}return [R(f[0]*Q),R(f[1]*Q)+1n]};

function div([a,b],[c,d]){if(c<=0n)throw Error("positive divisor required");return [fl(a*Q,a<0n?c:d),ce(b*Q,b>0n?c:d)];}
function halfs(a,b){return [a[0]-b[1],a[1]+b[1]]}
function atan(q){const x=rat(1,q),xx=mul(x,x);let v=x,S=z(0);for(let l=0;l<30;l++){const u=div(v,z(2*l+1));S=l%2?sub(S,u):add(S,u);v=mul(v,xx);}return halfs(S,div(v,z(61)));}
const pi=sub(mul(z(16),atan(5)),mul(z(4),atan(239)));
function trig(x,isSin){
const xx=mul(x,x);let u=isSin?x:z(1),s=z(0);
for(let j=0;j<30;j++){s=j%2?sub(s,u):add(s,u);const k=2*j+(isSin?1:0);u=div(mul(u,xx),z((k+1)*(k+2)));}
return halfs(s,u);
}
const sin=x=>trig(x,true),cos=x=>trig(x,false),r3=root(z(3));
const poly=(n,r)=>[mul(r,cos(div(pi,z(n)))),Array.from({length:n},(_,j)=>{const a=mul(pi,rat(2*j+1,n));return [cos(a),sin(a)];})];
const M=root(div(z(6),mul(z(13),sin(mul(pi,rat(2,13))))));
const S=poly(12,z(1)),T=poly(13,M);
const params=[[0,1,[rat(1,10),z(0)]],[1,500,[rat(-1,20),mul(r3,rat(1,20))]],[-3,1000,[rat(-1,20),mul(r3,rat(-1,20))]]];
const R=params.map(([a,b])=>[rat(b*b-a*a,b*b+a*a),rat(2*a*b,b*b+a*a)]),t=params.map(p=>p[2]);
const rot=([C,S],[x,y])=>[sub(mul(C,x),mul(S,y)),add(mul(S,x),mul(C,y))];
const vec=(f,a,b)=>[f(a[0],b[0]),f(a[1],b[1])];
const dot=(a,b)=>add(mul(a[0],b[0]),mul(a[1],b[1]));
const f=(p,i)=>vec(add,rot(R[i],p),t[i]);
const mag=rat(1,100000);
function check(a,msg){if(!a)throw Error(msg);}
function classify(p,P){
const [h,ns]=P, j=ns.map(n=>sub(h,dot(p,n)));
return j.every(([l,u])=>l>mag[1]) ? 1 : j.some(([l,u])=>u< -mag[1]) ? -1 : 0;
}
function sep(a,b){return a.some(([l,u],i)=>u+2n*mag[1]<b[i][0]||b[i][1]+2n*mag[1]<l);}
let pp=[],nn=[],p=[rat(-847,10000),rat(97719,100000)];
for(let i=0;i<6;i++){
 const u=classify(p,S),o=[0,1,2].map(j=>classify(f(p,j),T));text({i,source:u,targets:o});
 check(u===1,"source slack");check(o[0]===(i?1:-1)&&o[1]===-1&&o[2]===(i<5?1:-1),"target slack");
 check(pp.every(q=>sep(p,q)),"source disjoint");
 pp.push(p);if(i<5){const q=f(p,2); check(nn.every(x=>sep(q,x)),"target disjoint");nn.push(q);}
 p=vec(sub,f(p,2),t[0]);
}
check(M[1]<Q&&S[0][0]>rat(96,100)[1]&&T[0][0]>rat(96,100)[1],"radial solid cover radii");
check(rat(912,1000)[1]<mul(rat(96,100),rat(96,100))[0],"radial solid bound");
// Normalized rotations f0^{-1} f1 and f0^{-1} f2.
const [a,b]=[vec(sub,t[1],t[0]),vec(sub,t[2],t[0])];
const delta=vec(sub,vec(add,a,rot(R[1],b)),vec(add,b,rot(R[2],a)));
check(delta.some(([l,u])=>l>0n||u<0n),"nonzero translation commutator");
check(R[1][0][0]>rat(1,2)[1]&&R[1][0][1]<Q,"infinite order rational cosine");
text({result:"two-way solid cover, full-plane dense, strict Hall 6 to 5",diskRadius:0.00001});

