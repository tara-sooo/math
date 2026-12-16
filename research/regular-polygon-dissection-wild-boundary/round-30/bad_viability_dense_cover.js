// Exact nonbacktracking allowed-region test for the dense triangle-square cover fixture.
// Usage: node bad_viability_dense_cover.js
const abs=n=>n<0n?-n:n;
function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b];}return a;}
function field(a,b=0n,c=0n,e=0n,d=1n){if(!d)throw Error("zero denom");if(d<0n){a=-a;b=-b;c=-c;e=-e;d=-d;}const g=gcd(gcd(gcd(gcd(a,b),c),e),d);return [a/g,b/g,c/g,e/g,d/g];}
function I(a,b=1){return field(BigInt(a),0n,0n,0n,BigInt(b));}
const W=field(0n,1n),R=field(0n,0n,1n), O=I(0);
const a2=(x,y)=>[x[0]+y[0],x[1]+y[1]],n2=x=>[-x[0],-x[1]],m2=(x,y)=>[x[0]*y[0]+3n*x[1]*y[1],x[0]*y[1]+x[1]*y[0]],sqW=[0n,1n];
const sgn=n=>n===0n?0:n>0n?1:-1;
function s2([a,b]){const h=sgn(a),k=sgn(b);if(!h)return k;if(!k||h===k)return h;return h*sgn(a*a-3n*b*b);}
function sign([a,b,c,e]){const X=[a,c],Y=[b,e],m=s2(X),n=s2(Y);if(!m)return n;if(!n||m===n)return m;return m*s2(a2(m2(X,X),n2(m2(sqW,m2(Y,Y)))));}
const neg=x=>[-x[0],-x[1],-x[2],-x[3],x[4]];
const add=(x,y)=>field(x[0]*y[4]+y[0]*x[4],x[1]*y[4]+y[1]*x[4],x[2]*y[4]+y[2]*x[4],x[3]*y[4]+y[3]*x[4],x[4]*y[4]);
const sub=(x,y)=>add(x,neg(y));
function times(x,y){const X=[x[0],x[2]],Y=[x[1],x[3]],Z=[y[0],y[2]],V=[y[1],y[3]];const a=a2(m2(X,Z),m2(sqW,m2(Y,V))),b=a2(m2(X,V),m2(Y,Z));return field(a[0],b[0],a[1],b[1],x[4]*y[4]);}
function inv(x){const X=[x[0],x[2]],Y=[x[1],x[3]],d=x[4];const [a,b]=a2(m2(X,X),n2(m2(sqW,m2(Y,Y))));const t=[a,-b],v=m2(X,t),w=m2(n2(Y),t);return field(v[0]*d,w[0]*d,v[1]*d,w[1]*d,a*a-3n*b*b);}
const div=(x,y)=>times(x,inv(y));
const equal=(x,y)=>x.every((v,i)=>v===y[i]);
const peq=(x,y)=>equal(x[0],y[0])&&equal(x[1],y[1]);
const padd=(x,y)=>[add(x[0],y[0]),add(x[1],y[1])];
const psub=(x,y)=>[sub(x[0],y[0]),sub(x[1],y[1])];
const pscale=(x,a)=>x.map(z=>times(z,a));
const cross=(x,y)=>sub(times(x[0],y[1]),times(x[1],y[0]));
const h=times(W,I(1,4)),n=neg(h),b=times(R,I(-1,6));
const S=[[I(-1,2),b],[I(1,2),b],[O,times(R,I(1,3))]],T=[[n,n],[h,n],[h,h],[n,h]];
const pars=[[610,1602,1786],[199,-2087,-62],[-1172,986,-2582]].map(([d,x,y])=>[I(1e8-d*d,1e8+d*d),I(20000*d,1e8+d*d),I(x,10000),I(y,10000)]);
function rot(x,c,s){return [sub(times(c,x[0]),times(s,x[1])),add(times(s,x[0]),times(c,x[1]))];}
function F(x,i,source){const [c,s,a,b]=pars[i];return source?padd(rot(x,c,s),[a,b]):rot(psub(x,[a,b]),c,neg(s));}
function unique(P){const Z=[];for(const p of P)if(!Z.some(q=>peq(p,q)))Z.push(p);return Z;}
function clip(P,a,b){const d=psub(b,a),values=P.map(p=>cross(d,psub(p,a))),si=values.map(sign),O=[];
 for(let j=0;j<P.length;j++){const k=(j+1)%P.length;
  if(si[j]>=0)O.push(P[j]);
  if(si[j]*si[k]<0)O.push(padd(P[j],pscale(psub(P[k],P[j]),div(values[j],sub(values[j],values[k])))));
 }
 return unique(O);
}
function intersect(P,H){for(let i=0;i<H.length&&P.length;i++)P=clip(P,H[i],H[(i+1)%H.length]);return P;}
const say=x=>typeof text==="function"?text(x):console.log(JSON.stringify(x));
function routes(limit=30){
 const alive=[],visited=[];let deepest=[];
 // Work from either placement. A surviving word is an actual geometric nonbacktracking route, not an ownership.
 for(let root=0;root<2;root++){
  let cur=[{P:root?T:S,s:!root,w:[]}];let A=[1],V=[];
  for(let d=0;d<limit;d++){
   let next=[],count=0;
   for(const {P,s,w} of cur)for(let i=0;i<3;i++)if(!w.length||i!==w[w.length-1]){
    count++;
    const Z=intersect(P.map(x=>F(x,i,s)),s?T:S);
    if(Z.length)next.push({P:Z,s:!s,w:[...w,i]});
   }
   V.push(count);A.push(next.length);if(!next.length){deepest.push(cur.map(z=>z.w));break;}cur=next;
  }
  if(A[A.length-1])throw Error("unclosed recursion limit");
  alive.push(A);visited.push(V);
 }
 return {alive,visited,deepest,totalVisited:visited.flat().reduce((a,b)=>a+b,0)};
}
say(routes());
