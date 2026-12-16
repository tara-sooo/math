// Second dense triangle-square cover: exact invariant geometric route and eligibility.
// Usage: node viable_disk_extra_branch.js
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
const u=100000000n;
const pars=[[30664851,417338,19290274],[50000,-21092833,-4034337],[-23048477,5851098,-20190754]].map(row=>{const [d,x,y]=row.map(BigInt);return [I(u*u-d*d,u*u+d*d),I(2n*u*d,u*u+d*d),I(x,u),I(y,u)];});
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

function imageWord(x,w){let z=x;for(let j=0;j<w.length;j++)z=F(z,w[j],j%2===0);return z;}
function dot(x,y){return add(times(x[0],y[0]),times(x[1],y[1]));}
function aroundDisk(p,H,r){for(let j=0;j<H.length;j++){
 const x=H[j],e=psub(H[(j+1)%H.length],x),dp=cross(e,psub(p,x));
 if(sign(dp)<=0||sign(sub(times(dp,dp),times(times(r,r),dot(e,e))))<=0)return false;
}return true;}
function exactCycle(){
 const w=[0,1,2,0,1,2,0,2],b=imageWord([O,O],w),a=psub(imageWord([I(1),O],w),b);
 const c=[sub(I(1),a[0]),neg(a[1])];
 if(!sign(dot(c,c)))throw Error("not a rotation");
 const x=pscale([dot(b,c),cross(c,b)],inv(dot(c,c)));
 if(!peq(imageWord(x,w),x)||sign(sub(dot(a,a),I(1))))throw Error("false fixed point");
 const r=I(1,100), m=[]; let p=x;
 for(let j=0;j<=w.length;j++){
  if(!aroundDisk(p,j%2===0?S:T,r))throw Error("disk clearance failed "+j);
  m.push(j);if(j<w.length)p=F(p,w[j],j%2===0);
 }
 for(let k=-2;k<=2;k++)if(sign(sub(a[0],I(k,2)))===0)throw Error("rational angle not excluded");
 if(w[0]===w.at(-1)||w.some((i,j)=>j&&i===w[j-1]))throw Error("backtrack");
 const near=u=> (Number(u[0])+Number(u[1])*3**.25+Number(u[2])*3**.5+Number(u[3])*3**.75)/Number(u[4]);
 return {word:w,centerApprox:x.map(near),angleCosApprox:near(a[0]),marginCertified:"1/100",stages:m,infiniteAngle:true};
}
function exactCover(){
 const avg=(a,b)=>pscale(padd(a,b),I(1,2));
 const owns=(p,i,source)=>{
   const y=F(p,i,source),H=source?T:S;
   return H.every((v,j)=>sign(cross(psub(H[(j+1)%H.length],v),psub(y,v)))>0);
 };
 const out=[];
 for(let source of [true,false]){
  const todo=(source?[S]:[[T[0],T[1],T[2]],[T[0],T[2],T[3]]]).map(X=>[X,0]);
  let boxes=0,bigDepth=0,failed=false;
  while(todo.length&&boxes<10000){
    let [X,n]=todo.pop(); boxes++;bigDepth=Math.max(bigDepth,n);
    const masks=X.map(p=>[0,1,2].reduce((m,i)=>m|(owns(p,i,source)?1<<i:0),0));
    if(masks[0]&masks[1]&masks[2])continue;
    if(masks.some(m=>!m)||n>=25){failed=true;break;}
    const [a,b,c]=X,A=avg(a,b),B=avg(b,c),C=avg(c,a);
    todo.push([[a,A,C],n+1],[[b,B,A],n+1],[[c,C,B],n+1],[[A,B,C],n+1]);
  }
  out.push({source,boxes,bigDepth,success:!failed&&!todo.length});
 }
 return out;
}


function classify(p,H,r){
 let yes=true,no=false;
 for(let j=0;j<H.length;j++){
  const x=H[j],e=psub(H[(j+1)%H.length],x),dp=cross(e,psub(p,x)),side=sign(dp);
  const clear=sign(sub(times(dp,dp),times(times(r,r),dot(e,e))))>0;
  if(side<=0||!clear)yes=false;if(side<0&&clear)no=true;
 }
 return yes?"in-disk":no?"out-disk":"uncertain-disk";
}
function extras(){
 const w=[0,1,2,0,1,2,0,2],b=imageWord([O,O],w),a=psub(imageWord([I(1),O],w),b),c=[sub(I(1),a[0]),neg(a[1])];
 const x=pscale([dot(b,c),cross(c,b)],inv(dot(c,c))),r=I(1,100);let p=x,mask=[];
 for(let j=0;j<w.length;j++){
  const src=j%2===0,H=src?T:S;
  mask.push([0,1,2].map(i=>classify(F(p,i,src),H,r)));
  p=F(p,w[j],src);
 }
 const A=x=>F(F(x,0,true),1,false), B=x=>F(F(x,2,true),1,false);
 const AB=A(B([O,O])),BA=B(A([O,O]));
 if(peq(AB,BA))throw Error("commutator vanished");
 for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){const c=add(times(pars[i][0],pars[j][0]),times(pars[i][1],pars[j][1]));for(let k=-2;k<=2;k++)if(sign(sub(c,I(k,2)))===0)throw Error('finite pair angle');}
 const inside=(p,H)=>H.every((v,j)=>sign(cross(psub(H[(j+1)%H.length],v),psub(p,v)))>=0);
 const vertexSets=[true,false].map(src=>(src?S:T).map(p=>[0,1,2].filter(i=>inside(F(p,i,src),src?T:S))));
 return {mask,noncommutingRelatives:true,allPairAnglesInfinite:true,vertexSets};
}

function extraExtinction(){
 const w=[0,1,2,0,1,2,0,2],b=imageWord([O,O],w),a=psub(imageWord([I(1),O],w),b),c=[sub(I(1),a[0]),neg(a[1])];
 const x=pscale([dot(b,c),cross(c,b)],inv(dot(c,c)));let p=x;
 for(let j=0;j<7;j++)p=F(p,w[j],j%2===0);
 let q=F(p,1,false);
 let out=[];
 for(const n of [100,200,1000]){
  const r=I(1,n);let nodes=[{x:q,w:[1],src:true}],steps=[];
  for(let step=0;step<8&&nodes.length;step++){
   let next=[];
   for(let z of nodes)for(let i=0;i<3;i++)if(i!==z.w.at(-1)){
    const y=F(z.x,i,z.src);
    if(classify(y,z.src?T:S,r)!=="out-disk")
     next.push({x:y,w:[...z.w,i],src:!z.src});
   }
   steps.push(next.map(z=>z.w));nodes=next;
  }
  out.push({n,steps,extinct:nodes.length===0});
 }
 return out;
}

say(extraExtinction());
