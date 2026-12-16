// Exact projected R08 Level-Flux sharpness certificate. Usage: node level_flux_sharpness_rectangle.js
// K=Q(r,U), r=sqrt(3), U=sqrt(936r-144); tuples a+b*r+c*U+e*r*U over positive denominator.
const abs=n=>n<0n?-n:n;
function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b];}return a;}
function field(a,b=0n,c=0n,e=0n,d=1n){if(d===0n)throw Error("zero denominator");if(d<0n){a=-a;b=-b;c=-c;e=-e;d=-d;}const g=gcd(gcd(gcd(gcd(a,b),c),e),d);return [a/g,b/g,c/g,e/g,d/g];}
function I(a,b=1){return field(BigInt(a),0n,0n,0n,BigInt(b));}
const O=I(0),ONE=I(1),TWO=I(2),HALF=I(1,2),R=field(0n,1n),U=field(0n,0n,1n),W=[-144n,936n];
const a2=(x,y)=>[x[0]+y[0],x[1]+y[1]];
const n2=x=>[-x[0],-x[1]];
const m2=(x,y)=>[x[0]*y[0]+3n*x[1]*y[1],x[0]*y[1]+x[1]*y[0]];
const sgn=n=>n===0n?0:n>0n?1:-1;
function s2([a,b]){const h=sgn(a),k=sgn(b);if(!h)return k;if(!k||h===k)return h;return h*sgn(a*a-3n*b*b);}
function sign([a,b,c,e]){const X=[a,b],Y=[c,e],m=s2(X),n=s2(Y);if(!m)return n;if(!n||m===n)return m;return m*s2(a2(m2(X,X),n2(m2(W,m2(Y,Y)))));}
const neg=x=>[-x[0],-x[1],-x[2],-x[3],x[4]];
const add=(x,y)=>field(x[0]*y[4]+y[0]*x[4],x[1]*y[4]+y[1]*x[4],x[2]*y[4]+y[2]*x[4],x[3]*y[4]+y[3]*x[4],x[4]*y[4]);
const sub=(x,y)=>add(x,neg(y));
function mul(x,y){const X=x.slice(0,2),Y=x.slice(2,4),Z=y.slice(0,2),V=y.slice(2,4);const a=a2(m2(X,Z),m2(W,m2(Y,V))),b=a2(m2(X,V),m2(Y,Z));return field(...a,...b,x[4]*y[4]);}
function inv(x){const X=x.slice(0,2),Y=x.slice(2,4);const [a,b]=a2(m2(X,X),n2(m2(W,m2(Y,Y))));const t=[a,-b],v=m2(X,t),w=m2(n2(Y),t);return field(...v.map(k=>k*x[4]),...w.map(k=>k*x[4]),a*a-3n*b*b);}
const div=(x,y)=>mul(x,inv(y));
const cmp=(x,y)=>sign(sub(x,y));
const min=(...xs)=>xs.reduce((x,y)=>cmp(x,y)<=0?x:y);
const max=(...xs)=>xs.reduce((x,y)=>cmp(x,y)>=0?x:y);
const ab=x=>sign(x)<0?neg(x):x;
const approx=x=>(Number(x[0])+Number(x[1])*Math.sqrt(3)+(Number(x[2])+Number(x[3])*Math.sqrt(3))*Math.sqrt(936*Math.sqrt(3)-144))/Number(x[4]);
function assert(v,s){if(!v)throw Error(s);}
const fmt=x=>x.map(String);
const emit=x=>typeof text==="function"?text(x):console.log(JSON.stringify(x));

function check(c=I(5,4),e=HALF){
 const x=I(24),u=I(18),v=I(6),p=U,q=I(12),A=mul(I(936),R),d0=div(A,I(3)),H=mul(add(p,q),HALF),K=mul(sub(p,q),HALF);
 const C=sub(add(add(c,x),e),H),z=sub(C,c);
 const P0=div(mul(TWO,d0),x),P1=div(d0,mul(x,u)),P2=div(d0,mul(u,v)),Q1=div(A,mul(p,q));
 function P(y){const r=ab(sub(y,c));return cmp(r,x)>=0?O:cmp(r,u)>=0?mul(P2,sub(x,r)):cmp(r,v)>=0?mul(P1,sub(add(x,u),r)):P0;}
 function Q(y){const r=ab(sub(y,C));return cmp(r,H)>=0?O:mul(Q1,min(q,sub(H,r)));}
 function phase(y){for(let n=-28;n<=28;n++){let t=ab(sub(y,I(n)));if(cmp(t,HALF)<=0)return t;}throw Error("phase range");}
 function r(n,t){const y=add(I(n),t),ny=neg(y);return [P(y),P(ny),Q(y),Q(ny)];}
 const bk=[O,HALF];
 for(const k of [x,u,v]) bk.push(phase(add(c,k)),phase(sub(c,k)));
 for(const k of [H,K]) bk.push(phase(add(C,k)),phase(sub(C,k)));
 bk.sort(cmp);const ts=bk.filter((t,i)=>i===0||cmp(t,bk[i-1])!==0);
 assert(cmp(max(add(ab(c),x),add(ab(C),H)),I(27))<0,"host height bound");
 let totalTests=0,equalities=0, minStrict=null;
 for(const t of ts){
   let F=O, Z=r(-28,t);
   for(let n=-28;n<=28;n++){
     const N=r(n+1,t);
     F=add(F,sub(add(Z[0],Z[1]),add(Z[2],Z[3])));
     for(const M of [add(F,N[1]),add(F,Z[3]),sub(Z[0],F),sub(N[2],F)]){
       totalTests++;const f=sign(M);
       assert(f>=0,"negative capacity n="+n+" phase="+fmt(t).join(",")+" slack="+fmt(M).join(","));
       if(f===0)equalities++;
       else if(minStrict===null||cmp(M,minStrict)<0)minStrict=M;
     }
     Z=N;
   }
   assert(sign(F)===0,"uncancelled total mass");
 }
 // Verify R26/27 direct, shoulder, sheared tip, mixed hole and moment constraints too.
 const scal=[];
 const M=name=>slack=>{assert(sign(slack)>=0,name);scal.push([name,fmt(slack),approx(slack)]);};
 const k0=max(x,sub(sub(mul(TWO,H),x),e));
 M("C>=0")(C);M("nonempty h overlap")(sub(sub(H,mul(HALF,e)),c));
 M("source arithmetic cap")(sub(sub(k0,mul(TWO,c)),v));
 M("target arithmetic cap")(sub(add(k0,ONE),add(add(mul(TWO,c),x),sub(e,q))));
 M("positive shoulder")(sub(mul(mul(I(3),u),add(add(mul(TWO,v),e),max(O,sub(sub(sub(sub(mul(TWO,H),mul(TWO,c)),x),e),u)))),mul(p,q)));
 const tx=div(I(12),R), sx=mul(R,x), sxp=add(sx,tx), sxm=sub(sx,tx);
 const MM=add(mul(mul(u,p),ab(sub(mul(sxp,q),mul(mul(TWO,v),p)))),mul(mul(v,q),ab(sub(mul(sxm,p),mul(mul(TWO,u),q)))));
 const LQ=min(sub(add(add(mul(TWO,c),x),e),add(ONE,k0)),sub(add(v,e),ONE),sub(q,ONE));
 const LH=min(sub(add(mul(TWO,c),x),add(ONE,k0)),sub(v,ONE),sub(q,add(e,ONE)));
 M("Q sheared tip")(sub(mul(mul(mul(TWO,u),v),A),mul(LQ,MM)));
 M("H sheared tip")(sub(mul(mul(R,p),q),mul(LH,MM)));
 const aF=mul(mul(mul(TWO,v),p),p),bF=mul(mul(sxp,p),q);
 M("forward mixed hole")(sub(add(aF,max(aF,bF)),mul(mul(mul(TWO,v),A),min(sub(mul(TWO,sub(H,x)),e),sub(q,mul(TWO,C))))));
 const aR=mul(mul(u,sxp),q),bR=mul(mul(mul(TWO,u),v),p);
 M("reverse mixed hole")(sub(add(aR,max(aR,bR)),mul(mul(R,q),min(add(sub(mul(TWO,sub(x,H)),ONE),e),sub(sub(v,mul(TWO,c)),ONE)))));
 const var1=mul(I(624),sub(div(R,I(8)),I(5,24))),delta=add(add(mul(mul(TWO,c),z),mul(z,z)),var1);
 const sig2=add(mul(c,c),mul(I(624),I(5,24)));
 const lo=max(O,sub(c,delta)),hi=max(O,sub(sub(delta,c),ONE));
 M("one-label moment lower, squared")(sub(sig2,mul(lo,lo)));
 M("one-label moment upper, squared")(sub(sig2,mul(hi,hi)));
 return {J:72,Y:12,k:12,norm:5616,c:fmt(c),C:fmt(C),topDifference:fmt(e), phases:ts.map(t=>[fmt(t),approx(t)]), totalTests,equalities,leastPositiveSlack:[fmt(minStrict),approx(minStrict)], scalarSlacks:scal};
}
const corners=[[I(124,100),I(49,100)],[I(124,100),I(51,100)],[I(126,100),I(49,100)],[I(126,100),I(51,100)],[I(251,200),I(49,100)],[I(249,200),I(51,100)]];
for(const [c,e] of corners){const r=check(c,e);emit({c:r.c,e:r.topDifference,phases:r.phases.length,tests:r.totalTests,exactZero:r.equalities,minSlack:r.leastPositiveSlack});}
