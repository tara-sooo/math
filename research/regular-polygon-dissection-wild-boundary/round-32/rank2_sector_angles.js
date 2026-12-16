// Exact outward interval certificate for the two rank-two sector-return angles.
// Usage: node rank2_sector_angles.js
const Q=1n<<120n;
const Z=n=>[n*Q,n*Q];
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
const ce=(a,b)=>-fl(-a,b);
const cmp=(a,b)=>a<b?-1:a>b?1:0;
const add=([a,b],[c,d])=>[a+c,b+d], neg=([a,b])=>[-b,-a],sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>{const t=[a*c,a*d,b*c,b*d].sort(cmp);return [fl(t[0],Q),ce(t[3],Q)];};
const div=([a,b],d)=>[fl(a,d),ce(b,d)];
function ir(n){if(n<0n)throw Error("negative root");if(!n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let b=(a+n/a)/2n;if(b>=a)return a;a=b;}}
const root=([a,b])=>[ir(a*Q),ir(b*Q)+1n];
function complex([a,b],[c,d]){return [sub(mul(a,c),mul(b,d)),add(mul(a,d),mul(b,c))];}
function pow(a,n){let r=[Z(1n),Z(0n)];while(n){if(n%2)r=complex(r,a);n=Math.floor(n/2);if(n)a=complex(a,a);}return r;}
const l=div(sub(Z(1n),root(Z(13n))),4n),r=div(sub(Z(1n),root(Z(2n))),2n);
const u=[l,root(sub(Z(1n),mul(l,l)))],v=[r,root(sub(Z(1n),mul(r,r)))];
const U=pow(u,124),V=complex(pow(u,2132),v),beta=neg(V[1]);
if(!(U[0][0]>0n&&V[0][0]>0n&&U[1][0]>0n&&beta[0]>0n&&U[1][1]*100000n<251n*Q&&beta[1]*100000n<165n*Q))throw Error("angle enclosure failed");
const approx=x=>x.map(a=>Number(a)/Number(Q));
const out={sinAlpha:approx(U[1]),sinBeta:approx(beta),positiveReal:true,alphaLt:"252/100000",betaLt:"166/100000"};
if(typeof text==="function")text(out);else console.log(JSON.stringify(out));
