/* Independent fixed-point interval replay for the small-side cases of the
   Round 34 exclusive-rim proof. Run: node audit_shared_rim_inequalities.mjs
   All printed endpoints are integer multiples of 10^-22. All decisions use
   outward-rounded BigInt arithmetic, never floating point. In each series the
   alternating terms decrease on the stated range; the last two truncations
   enclose the true value. pi is enclosed by Machin's identity. For fixed
   area rf(m,n)=(r_n/r_m)^2; a(k,n)=pi*k/n. Positivity of all eight differences
   supplies exactly the small discrete comparisons, not the geometric proof. */
function check() {
const U=10n**22n;
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b), ce=(a,b)=>-fl(-a,b);
const I=(x)=>[BigInt(x)*U,BigInt(x)*U], add=(a,b)=>[a[0]+b[0],a[1]+b[1]], neg=a=>[-a[1],-a[0]], sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>{const c=a.flatMap(x=>b.map(y=>x*y));return [fl(c.reduce((x,y)=>x<y?x:y),U),ce(c.reduce((x,y)=>x>y?x:y),U)]}, inv=a=>{if(a[0]<=0n)throw Error("positive");return [fl(U*U,a[1]),ce(U*U,a[0])]}, div=(a,b)=>mul(a,inv(b)),rat=(p,q)=>div(I(p),I(q)),plus=(...xs)=>xs.reduce(add,I(0));
const jet=(x,mode,n=15)=>{ // sin,cos,atan on 0<x<=2*pi/5; truncate with alternating bracket
let term=mode==="cos"?I(1):x, s=I(0), old;const x2=mul(x,x);for(let k=0;k<=n;k++){old=s;s=add(s,k%2?neg(term):term);let p=mode==="cos"?2*k:2*k+1;
if(mode==="atan") term=div(mul(mul(term,x2),I(2*k+1)),I(2*k+3));else term=div(mul(term,x2),I((p+1)*(p+2)));}
return [n%2?s[0]:old[0],n%2?old[1]:s[1]];};
const pi=sub(mul(I(16),jet(rat(1,5),"atan",21)),mul(I(4),jet(rat(1,239),"atan",9))),a=(k,n)=>mul(pi,rat(k,n)),C=(k,n)=>jet(a(k,n),"cos"),S=(k,n)=>jet(a(k,n),"sin"),T=(k,n)=>div(S(k,n),C(k,n)),rf=(m,n)=>div(mul(I(m),T(1,m)),mul(I(n),T(1,n)));
const b=(x)=>[x[0].toString(),x[1].toString()];
// Exact comparisons per item. Support lower vs apothem: both sides squared when needed.
const test=(name,lhs,rhs)=>{if(lhs[0]<=rhs[1])throw Error(name);return [name,b(lhs),">",b(rhs),b(sub(lhs,rhs))];};
const sq=x=>mul(x,x), half=rat(1,2);
return [test("n4",(sq)(mul(half,add(I(1),C(1,12)))),rf(5,4)),
test("n7",sq(mul(half,add(I(1),C(1,21)))),rf(8,7)),
test("n5≥7",sq(sub(I(1),div(sub(I(1),C(2,15)),mul(I(2),add(I(1),C(1,5)))))),rf(7,5)),
test("D6>D5",mul(I(5),S(2,5)),mul(I(6),mul(S(1,3),sq(C(1,10))))),
test("n3≥6",sq(rat(5,2)),mul(I(9),rf(6,3))),
test("n3,m5",sq(add(rat(3,2),inv(C(1,15)))),mul(I(9),rf(5,3))),
test("n3,m4 small delta",sq(add(I(2),C(1,4))),mul(I(9),rf(4,3))),
test("n3,m4 large delta",sq(add(I(2),C(1,6))),mul(I(9),rf(4,3)))];
}
for (const row of check()) console.log(JSON.stringify(row));
