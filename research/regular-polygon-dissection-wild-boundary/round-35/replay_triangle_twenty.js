// Independent JavaScript replay of the finite box enumeration in triangle_twenty.md.
// Node.js, no packages. Initialization uses a common BigInt denominator per motion.
// The Python certificate also verifies the analytic constants by rational inequalities.
// All Number values in predicates are integers below 2^53. floor(N / 10^6)
// is safe: the pre-rounding quotient is < 10^8 in modulus, and is either an
// exactly representable integer or at distance >= 10^-6 from any integer.
// Keep the four priorities in order to compare every count with the Python run.
"use strict";
const D = 1000000, R = 1548800;
const rates = [131,137,144,153,164,178,199,228,266,295,326];
function upper(k, Q) {
  const a = 1733 * (2 * Math.abs(k) + 1);
  let i = 0;
  while (i < 10 && a > ((i === 9 ? 680 : 250+50*i) - 61)*Q) ++i;
  return rates[i];
}

function matrix(i, flip, k, Q, B, quadrant) {
  // V_i = (r,s)/2 and U = (u,v)/d in the basis 1, sqrt(-3).
  const r = [2n,-1n,-1n][i], s = [0n,1n,-1n][i];
  const u = BigInt(Q*Q-3*k*k), v = BigInt(2*k*Q), d = BigInt(Q*Q+3*k*k);
  const m = 4000000n;
  const wx = BigInt(quadrant < 0 ? 800000 : (quadrant & 2 ? 2300000 : -300000)) * BigInt(B);
  const wy = BigInt(quadrant < 0 ? 0 : (quadrant & 1 ? 577350 : -577350)) * BigInt(B);
  // scaled w-U
  const x = wx*d - m*BigInt(D)*u, y = wy*d - m*BigInt(D)*v;
  const p = u*r-3n*v*s, q = v*r+u*s;
  function fl(a,b) { return Number(a>=0n ? a/b : -((-a+b-1n)/b)); }
  // V_i^2 = conjugate(V_i).
  return {
    X:fl(p*x-3n*q*y,2n*m*d*d), Y:fl(q*x+p*y,2n*m*d*d),
    A:fl(-BigInt(D)*(flip ? r*u+3n*s*v : 2n*u),2n*d),
    B:fl(-BigInt(D)*(flip ? r*v-s*u : 2n*v),2n*d),
    a:Number(r)*R/2, b:Number(s)*R/2, sign:flip ? -1 : 1
  };
}

function margin(x,y) {return R+Math.min(2*x,-x-3*Math.abs(y));}
function points(N, isSource) {
  const list = [];
  for (let a = -N; a < 2*N; ++a) for(let b = -N; b <= N; ++b) {
    const x = Math.floor(a*D/N), y = Math.floor(b*D/N);
    if (isSource ? margin(x,y)>6800 : x*x+3*y*y<987600**2) list.push(x,y);
  }
  return new Int32Array(list);
}

// One bit per probe. Directly record both a successful exclusion by an
// individual slot and the exclusions by a competitor at a carried probe.
function evaluate(t, P, source, outside, inside, C, transported) {
  const no = new Int32Array(Math.ceil(P.length/64));
  const yes = transported ? new Int32Array(no.length) : null;
  for(let n=0; n<P.length; n+=2) {
    let x,y;
    if(source) {
      const a=P[n]-t.a, b=(P[n+1]-t.b)*t.sign;
      x=t.X+Math.floor((t.A*a-3*t.B*b)/D);
      y=t.Y+Math.floor((t.B*a+t.A*b)/D);
    } else {
      const a=P[n]-t.X, b=P[n+1]-t.Y;
      x=t.a+Math.floor((t.A*a+3*t.B*b)/D);
      y=t.b+t.sign*Math.floor((t.A*b-t.B*a)/D);
    }
    const v = source ? x*x+3*y*y : -margin(x,y);
    if(v>outside) no[n>>6]|=1<<((n>>1)&31);
    if(transported) {
      C[n]=x; C[n+1]=y;
      if(v<inside) yes[n>>6]|=1<<((n>>1)&31);
    }
  }
  return [no,yes];
}
function intersect(a,b,c) {
  for(let k=0;k<a.length;++k) if(a[k]&b[k]&c[k]) return true;
  return false;
}
function collision(slots, dir, guard) {
  // For a pair of demanding slots, both probes must survive their internal
  // tests and all four competitor tests.
  const pure = slots.map(e=>e[dir][1]);
  const fail = slots.map((e,i)=>slots.map((other,j)=>i===j?null:guard(e,other,dir)));
  for(let i=0;i<3;++i) {
    const j=(i+1)%3, k=(i+2)%3;
    const a=pure[i], b=pure[j], c=fail[i][j], d=fail[j][i], e=fail[i][k], f=fail[j][k];
    for(let h=0;h<a.length;++h) if(a[h]&b[h]&c[h]&d[h]&e[h]&f[h]) return true;
  }
  return false;
}

function step(flips,Q,boxes,fine) {
  const N={48:12,144:18,432:32,1296:48}[Q], P=points(N,true), T=points(N,false);
  const shift=Math.ceil(1740000/Q);
  const tally=[0,0,0,0,0], pending=[];
  const cache = new Map();
  let edges=0;
  function slot(i,k,B,z) {
    const key=[i,k,B,z].join("/");
    if(cache.has(key)) return cache.get(key);
    const u= B*(fine ? 42 : 70)/100;
    const a=shift+u+6600, b=2*shift+u+100;
    const t=matrix(i,i<flips,k,Q,B,z);
    const src = new Int32Array(P.length), tgt = new Int32Array(T.length);
    const item = {key,t,src,tgt,
      sp:evaluate(t,P,true,(D+a)**2,(987600-a)**2,src,true),
      tp:evaluate(t,T,false,2*b,-2*b,tgt,true),
      cross:new Map(), cutoff:4*shift+2*u+6700};
    cache.set(key,item);
    return item;
  }
  function guard(a,b,dir) {
    const id = b.key + dir;
    if(!a.cross.has(id)) {
      const k = dir==="sp"
        ? evaluate(b.t,a.src,false,2*a.cutoff,0,null,false)[0]
        : evaluate(b.t,a.tgt,true,(D+a.cutoff+6500-shift)**2,0,null,false)[0];
      a.cross.set(id,k); ++edges;
    }
    return a.cross.get(id);
  }
  function decide(x,y,z) {
    if(intersect(x.sp[0],y.sp[0],z.sp[0])) return 0;
    if(intersect(x.tp[0],y.tp[0],z.tp[0])) return 1;
    if(collision([x,y,z],"sp",guard)) return 2;
    if(collision([x,y,z],"tp",guard)) return 3;
    return 4;
  }
  function budget(t){return 3000*Math.ceil(t.reduce((a,v)=>a+124*upper(v,Q),0)/3000);}
  boxes.sort((v,w)=>budget(v)-budget(w) || v[0]-w[0] || v[1]-w[1] || v[2]-w[2]);
  let prev=-1;
  for (const t of boxes) {
    const B=budget(t);
    if (B!==prev || cache.size>600 || edges>16000) {cache.clear(); edges=0; prev=B;}
    for(let h=0;h<(fine?64:1);++h) {
      const result=decide(...t.map((v,i)=>slot(i,v,B,fine?(h>>(2*i))&3:-1)));
      ++tally[result];
      if(result===4) pending.push(t);
    }
  }
  output(flips,Q,fine?"fine":"coarse",tally);
  return pending;
}
function run(flips) {
  let current=[];
  for(let i=-12;i<=12;++i)for(let j=-12;j<=12;++j)for(let k=-12;k<=12;++k)current.push([i,j,k]);
  for(const Q of [48,144,432,1296]) {
    const pending=step(flips,Q,current,false);
    if(!pending.length) return;
    if(Q===1296) {
      if(step(flips,Q,pending,true).length)throw Error("surviving pose boxes");
      return;
    }
    current=[];
    for(const [a,b,c] of pending)for(let i=-1;i<=1;++i)for(let j=-1;j<=1;++j)for(let k=-1;k<=1;++k){
      const triple=[3*a+i,3*b+j,3*c+k];
      if(triple.every(v=>Math.abs(v)*4<=3*Q))current.push(triple);
    }
  }
}
function output(flips,Q,mode,tally){console.log(flips,Q,mode,JSON.stringify(tally));}
for (let flips=0;flips<=3;++flips) run(flips);
