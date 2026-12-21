/* Exact deterministic certificate. Stand-alone node, no packages. */
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let r=a%b;a=b;b=r}return a||1n}
class Q{constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){d=-d;n=-n}let g=gcd(n,d);this.n=n/g;this.d=d/g}
add(y){return new Q(this.n*y.d+y.n*this.d,this.d*y.d)} sub(y){return new Q(this.n*y.d-y.n*this.d,this.d*y.d)} mul(y){return new Q(this.n*y.n,this.d*y.d)} div(y){return new Q(this.n*y.d,this.d*y.n)} neg(){return new Q(-this.n,this.d)} abs(){return this.n<0n?this.neg():this} cmp(y){let z=this.n*y.d-y.n*this.d;return z<0n?-1:z>0n?1:0}}
const q=(a,b=1)=>new Q(a,b),zero=q(0),one=q(1),two=q(2),half=q(1,2);
function mx(a,b){return a.cmp(b)>0?a:b}
function norm2(v){return v[0].mul(v[0]).add(v[1].mul(v[1]))}
function linf(v){return mx(v[0].abs(),v[1].abs())}
function neg(v){return v.map(q=>q.neg())}
function sub(v,w){return v.map((a,i)=>a.sub(w[i]))}
function mr(A,x){return [A[0].mul(x[0]).add(A[1].mul(x[1])),A[2].mul(x[0]).add(A[3].mul(x[1]))]}
function compose(A,B){let p=mr(A,[B[0],B[2]]),q=mr(A,[B[1],B[3]]),v=evalF(A,[B[4],B[5]]);return [p[0],q[0],p[1],q[1],v[0],v[1]]}
function evalF(A,p){let u=mr(A,p);return [u[0].add(A[4]),u[1].add(A[5])]}
function motion(center,t,sign){let d=one.add(t.mul(t)),a=one.sub(t.mul(t)).div(d),b=t.mul(two).div(d);let A=[a,b.neg().mul(sign),b,a.mul(sign)],offset=neg(mr(A,center));return [A.concat(offset),[A[0],A[2],A[1],A[3],center[0],center[1]]]}
const data=[[[q(3,2000),q(97,200)],zero,one],[[q(-2,25),q(-163,500)],q(19,15),one],[[q(289,1000),q(-53,125)],q(17),q(-1)]];
const raw=data.map(z=>motion(...z)),F=raw.map(z=>z[0]),B=raw.map(z=>z[1]),bsf=F.map(f=>B.map(b=>compose(b,f))),fsb=B.map(b=>F.map(f=>compose(f,b)));
const aL=q(88622,100000),aU=q(88623,100000),eps=q(1,185),rL=one.sub(eps),rU=one.add(eps);
function incircle(p,r){return r.cmp(zero)>0&&norm2(p).cmp(r.mul(r))<0}
function outcircle(p,r){return norm2(p).cmp(r.mul(r))>0}
function insquare(p,r){return linf(p).cmp(r)<0}
function outsquare(p,r){return linf(p).cmp(r)>0}
function validate(k,p,buffer){let yes=false,notForced=0;for(let i=0;i<3;i++){let y=evalF(k?B[i]:F[i],p);if(k?insquare(y,aL.sub(buffer)):incircle(y,rL.sub(buffer)))yes=true;
let safe=k?outsquare(y,aU.add(buffer)):outcircle(y,rU.add(buffer));
for(let j=0;j<3&&!safe;j++)if(i!=j){let x=evalF(k?fsb[i][j]:bsf[i][j],p);safe=k?incircle(x,rL.sub(buffer)):insquare(x,aL.sub(buffer))}if(safe)notForced++;}return yes&&notForced>=2}
function walk(k){let run=[[zero,zero,k?rU:aU,0]],count=0,leaves=0,depth=0;while(run.length){let [x,y,h,n]=run.pop();if(k&&outcircle([mx(zero,x.abs().sub(h)),mx(zero,y.abs().sub(h))],rU))continue;count++;depth=Math.max(depth,n);if(validate(k,[x,y],h.mul(two))){leaves++;continue}if(n>=21)throw Error("uncertified cell "+[k,n,Number(x.n)/Number(x.d),Number(y.n)/Number(y.d)]);let d=h.mul(half);for(let i of[d,d.neg()])for(let j of[d,d.neg()])run.push([x.add(i),y.add(j),d,n+1])}return [count,leaves,depth]}
function star(){let y=[q(-1,5),q(3,5)],rad=q(1,100),xs=B.map(f=>evalF(f,y));if(!incircle(y,rL.sub(rad))||!outsquare(xs[0],aU.add(rad))||!insquare(xs[1],aL.sub(rad))||!insquare(xs[2],aL.sub(rad)))throw Error("central star");
let ys=[y,evalF(F[0],xs[1]),evalF(F[1],xs[2])];for(let j=1;j<3;j++){if(!incircle(ys[j],rL.sub(rad)))throw Error("leaf outside");for(let h=0;h<3;h++)if(h!==j-1&&!outsquare(evalF(B[h],ys[j]),aU.add(rad)))throw Error("nonexclusive leaf");}for(let i=0;i<3;i++)for(let j=0;j<i;j++)if(!outcircle(sub(ys[i],ys[j]),rad.mul(two)))throw Error("target overlap");if(!outcircle(sub(xs[1],xs[2]),rad.mul(two)))throw Error("source overlap");return "three disjoint target disks force two source disks"}
function group(){let g=compose(B[0],F[1]),h=compose(B[0],F[2]),hh=compose(h,h);if(hh[4].cmp(zero)==0&&hh[5].cmp(zero)==0)throw Error("no glide");if(![g[0].mul(two).d,g[3].mul(two).d].every(z=>z>1n))throw Error("integer rotation trace");return "infinite rotation, nonzero glide square"}
console.log(JSON.stringify({source:walk(0),target:walk(1),star:star(),group:group()}));