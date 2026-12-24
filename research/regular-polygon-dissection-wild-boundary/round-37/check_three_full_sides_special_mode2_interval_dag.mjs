// Integer interval DAG with geometrical disjunctions. LP is an untrusted witness generator.
// Run with node. Directions t=tan(delta/2) in millionths; +/-2000000 are isolated +/-120 degree charts.
"use strict";
const D=1000000,T=1000000,MAX=2**52;
function ensure(b,s){if(!b)throw Error(s)}
function bf(a,b){ensure(b>0n,"positive denominator");return a>=0n?a/b:-((-a+b-1n)/b)}
function bri(a,b=1n){return [Number(bf(a*BigInt(D),b)),Number(-bf(-a*BigInt(D),b))]}
function ag(t0,t1){if(t0===t1&&Math.abs(t0)===2*T)return [[-D/2,-D/2],t0>0?[866025,866026]:[-866026,-866025]];
 ensure(Number.isSafeInteger(t0)&&Number.isSafeInteger(t1)&&t0<=t1&&Math.abs(t0)<T&&Math.abs(t1)<T,"bad angular range");
 let a=BigInt(t0),b=BigInt(t1),h=BigInt(T),h2=h*h,m=BigInt(t0*t1<=0?0:Math.min(Math.abs(t0),Math.abs(t1))),M=BigInt(Math.max(Math.abs(t0),Math.abs(t1)));
 return [[bri(h2-M*M,h2+M*M)[0],bri(h2-m*m,h2+m*m)[1]],[bri(2n*h*a,h2+a*a)[0],bri(2n*h*b,h2+b*b)[1]]]; }
function make(sign,mode,opt){
 const n=mode<0?14:16,E=[0,1,2].map(i=>sign>>i&1?-1:1),d=[],dict=new Map();let mask=0;
 function addNode(k,a,b){const yy=k+":"+a+":"+b;if(dict.has(yy))return dict.get(yy);let i=d.length;d.push([k,a,b]);dict.set(yy,i);return i}
 const ct=(a,b=a)=>addNode(0,a,b), z=ct(0),one=ct(D),negone=ct(-D),half=ct(D/2); // zero MUST have ID 0
 function us(k){return addNode(1,k,0)}
 function plus(a,b){if(a===0)return b;if(b===0)return a;if(d[a][0]===3&&d[a][1]===b||d[b][0]===3&&d[b][1]===a)return 0;return addNode(2,Math.min(a,b),Math.max(a,b))}
 function neg(a){if(a===0)return 0;if(d[a][0]===3)return d[a][1];if(a===one)return negone;if(a===negone)return one;return addNode(3,a,0)}
 const minus=(a,b)=>plus(a,neg(b));
 function times(a,b){if(a===0||b===0)return 0;if(a===one)return b;if(b===one)return a;if(a===negone)return neg(b);if(b===negone)return neg(a);return addNode(4,Math.min(a,b),Math.max(a,b))}
 const rt=ct(1732050,1732051),H=ct(1316074,1316075),r=ct(759835,759836);
 const sd=BigInt(D);ensure(1732050n**2n<3n*sd**2n&&1732051n**2n>3n*sd**2n&&1316074n**4n<3n*sd**4n&&1316075n**4n>3n*sd**4n&&3n*759835n**4n<sd**4n&&3n*759836n**4n>sd**4n,"root brackets");
 const rt2=times(rt,half),W=[[0,negone],[rt2,half],[neg(rt2),half]],S=[[0,H],[neg(r),0],[r,0]],inN=[[0,one],[one,0],[negone,0]],C=[0,0,one],Q=[[0,0],[one,0],[one,one],[0,one]],edges=[[0,1],[0,3],[1,2]],pairs=[[0,1],[0,2],[1,2]];
 const M=W.map(([a,b],i)=>{const c=us(2*i),s=us(2*i+1),p=neg(inN[i][0]),q=neg(inN[i][1]),u=minus(times(p,c),times(q,s)),v=plus(times(p,s),times(q,c)); return E[i]===1?[[plus(times(u,a),times(v,b)),minus(times(u,b),times(v,a))],[minus(times(v,a),times(u,b)),plus(times(v,b),times(u,a))]]:
 [[minus(times(u,a),times(v,b)),plus(times(u,b),times(v,a))],[plus(times(v,a),times(u,b)),minus(times(v,b),times(u,a))]]});
 const MT=M.map(m=>[[m[0][0],m[1][0]],[m[0][1],m[1][1]]]);
 const ac=t=>{let p=Array(n+1).fill(0);p[0]=t;return p};
 const av=k=>{let p=ac(opt.recenter?us(6+2*(k-1)):0);p[k]=opt.recenter?us(6+2*(k-1)+1):one;return p};
 const add=(a,b)=>a.map((v,i)=>plus(v,b[i])),na=a=>a.map(neg),mul=(k,a)=>a.map(v=>times(k,v)),sub=(a,b)=>add(a,na(b));
 const Padd=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],Psub=(a,b)=>[sub(a[0],b[0]),sub(a[1],b[1])],dot=(v,p)=>add(mul(v[0],p[0]),mul(v[1],p[1])),step=(B,p)=>B.map(w=>dot(w,p)),pc=p=>p.map(ac);
 const ip=(p,q,k)=>p.map((v,i)=>add(ac(v),mul(minus(q[i],v),av(k)))),Y=S.map((_,i)=>{if(!opt.cornerParent)return [av(2*i+1),av(2*i+2)];if(i===2)return pc(Q[1]);
  const [al,ah,bl,bh]=opt.cornerParent[i],a=add(ac(ct(al)),mul(ct(ah-al),av(2*i+1))),b=add(ac(ct(bl)),mul(ct(bh-bl),av(2*i+2)));
  const c=us(2*i),s=us(2*i+1),is3=ct(577350,577351),k=plus(neg(s),times(c,is3)),ell=add(ac(plus(c,times(s,is3))),mul(k,sub(b,a))),fp=minus(times(rt2,c),times(half,s)),gp=plus(times(rt2,s),times(half,c));
  const X=sub(sub(ac(half),a),mul(fp,ell)),Y=sub(ac(half),mul(gp,ell));return i===0?[add(ac(half),Y),sub(ac(half),X)]:[sub(ac(half),X),sub(ac(half),Y)]}),PS=S.map(pc),f=(i,x)=>Padd(Y[i],step(M[i],Psub(x,PS[i]))),g=(i,x)=>Padd(PS[i],step(MT[i],Psub(x,Y[i]))),ins=x=>W.map((w,i)=>sub(dot(w,x),ac(i===0?0:times(half,H)))),inq=x=>[na(x[0]),sub(x[0],ac(one)),na(x[1]),sub(x[1],ac(one))],hb=(i,x)=>add(ac(C[i]),dot(inN[i],f(i,x)));
 let rows=[],rowIds=new Map();function row(p){let k=p.join(",");if(rowIds.has(k))return rowIds.get(k);let h=rows.length;rows.push(p);rowIds.set(k,h);return h}
 const base=[],grp=[],baseAdd=v=>base.push(...v.map(row)),altern=z=>[[z[0],z[1]],[na(z[0]),na(z[1])],[z[2],z[3]],[na(z[2]),na(z[3])]];
 if(opt.special){let idx0=opt.special;for(let i=0;i<3;i++)if(idx0[i]){let endpoint=([[1,0],[0,3],[2,1]])[i][idx0[i]-1],p=Psub(Y[i],pc(Q[endpoint]));baseAdd([p[0],na(p[0]),p[1],na(p[1])]);}}
 for(let p of Y)baseAdd(inq(p));
 const bars=edges.map((e,i)=>e.map(k=>g(i,pc(Q[k]))));for(let b of bars)for(let p of b)baseAdd(ins(p));
 const arms=[],norm=[];
 for(let h=0;h<3;h++){let [i,j]=pairs[h],x=ip(S[i],S[j],7+h);for(let [v,w] of [[i,j],[j,i]]){let p=f(v,x);baseAdd(inq(p));let ax=W[3-v-w].map(neg),nv=M[v].map(row=>plus(times(row[0],ax[0]),times(row[1],ax[1])));arms.push({v,w,p,h:E[v]*(w===(v+1)%3?1:-1),n:nv})}}
 let top=[av(10),ac(one)];for(let i of [1,2])baseAdd(ins(g(i,top)));
 let ps=[add(mul(plus(r,r),av(11)),ac(neg(r))),mul(H,av(12))],pt=[av(13),av(14)];baseAdd(ins(ps));for(let i=0;i<3;i++){baseAdd(inq(f(i,ps)));baseAdd(ins(g(i,pt)))}
 for(let a=0;a<6;a++)for(let b=a+1;b<6;b++){let i=arms[a],j=arms[b];if(i.v===j.v)continue;let z=[];for(let [u,v] of [[i,j],[j,i]])for(let p of [Y[v.v],v.p])z.push(dot(u.n,Psub(p,Y[u.v])));let ops=altern(z);if(i.h!==j.h)ops.push([z[0],z[2]]);grp.push(ops.map(op=>op.map(row)))}
 for(let h=0;h<3;h++){let [i,j]=pairs[h],z=[...bars[j].map(x=>hb(i,x)),...bars[i].map(x=>hb(j,x))],op=altern(z);
  if(h===mode){let ti=ip(Q[edges[i][0]],Q[edges[i][1]],15),tj=ip(Q[edges[j][0]],Q[edges[j][1]],16),dif=Psub(g(i,ti),g(j,tj));for(let ei=0;ei<(i?1:2);ei++)for(let ej=0;ej<(j?1:2);ej++){let oi=i?0:ei?2:1,oj=j?0:ej?2:1;op.push([dif[0],na(dif[0]),dif[1],na(dif[1]),na(z[ej]),z[1-ej],na(z[2+ei]),z[3-ei],...inq(f(i,bars[j][ej])),...inq(f(j,bars[i][ei])),...ins(g(oi,ti)),...ins(g(oj,tj))])}}
  grp.push(op.map(a=>a.map(row)))}
 // In source, the small corner triangle of radial side L/16 is entirely protected:
 // distance from either other source apex >=15L/16>sqrt(2) exceeds the diameter of Q.
 // The projected triangles have disjoint interiors.  A physical arm of another label
 // also avoids each protected triangle's ordinary interior.
 if(opt.protected){let ds=[],ns=[],frac=ct(D/16);for(let i=0;i<3;i++){let loc=S.map((v,h)=>h===i?v:v.map((a,k)=>plus(S[i][k],times(frac,minus(a,S[i][k])))));ds[i]=loc.map(v=>f(i,pc(v)));ns[i]=W.map(w=>M[i].map(v=>plus(times(v[0],w[0]),times(v[1],w[1]))));for(let p of ds[i])baseAdd(inq(p))}
  for(let [i,j] of pairs){let ops=[];for(let [p,q] of [[i,j],[j,i]])for(let h=0;h<3;h++){let edge=ds[p][(h+1)%3];ops.push(ds[q].map(x=>na(dot(ns[p][h],Psub(x,edge)))))}
   grp.push(ops.map(op=>op.map(row)))}
  for(let i=0;i<3;i++)for(let a of arms){if(i===a.v)continue;let pts=[Y[a.v],a.p],ops=[];for(let h=0;h<3;h++){let ed=ds[i][(h+1)%3];ops.push(pts.map(x=>na(dot(ns[i][h],Psub(x,ed)))))}
   let o=ds[i].map(x=>dot(a.n,Psub(x,Y[a.v])));ops.push(o,o.map(na));grp.push(ops.map(op=>op.map(row)))}
 }
 let ids=rows.map(r=>Int32Array.from(r)),L=new Float64Array(d.length),U=new Float64Array(d.length),flat=new Float64Array(rows.length*(n+1));
 let typ=Int8Array.from(d,x=>x[0]),arg=Int32Array.from(d,x=>x[1]),brg=Int32Array.from(d,x=>x[2]);
 function evaluate(B,box){
  let iv=[];for(let p of B)iv.push(...ag(...p));if(opt.recenter){for(let i=0;i<n;i++){let a=box?box[i][0]:0,b=box?box[i][1]:D;iv.push([a,a],[b-a,b-a])}}
  for(let i=0;i<d.length;i++){let k=typ[i],a=arg[i],b=brg[i],l,u;
   if(k===0){l=a;u=b}else if(k===1){l=iv[a][0];u=iv[a][1]}else if(k===2){l=L[a]+L[b];u=U[a]+U[b]}else if(k===3){l=-U[a];u=-L[a]}else{let p=L[a]*L[b],q=L[a]*U[b],r=U[a]*L[b],s=U[a]*U[b];let low=Math.min(p,q,r,s),up=Math.max(p,q,r,s);ensure(Math.max(-low,up)<MAX,"factor overflow");l=Math.floor(low/D);u=Math.ceil(up/D)}
   ensure(Math.max(-l,u)<2**30,"row overflow");L[i]=l;U[i]=u;
  }
  for(let k=0;k<ids.length;k++){let aa=ids[k],j=k*(n+1);let norm=0;for(let i=0;i<=n;i++){flat[j+i]=L[aa[i]];norm+=Math.abs(flat[j+i])}ensure(norm*D<MAX,'integer row product budget')}
 }
 return {n,base,grp,flat,evaluate,nodes:d.length,rows:rows.length};
}
// Feasible dictionary for max z subject to A x + z <= M+b, 0<=x<=1, z>=0.
// Rows in R include constants d and express d + A x <=0. No other output of
// this floating solver is trusted except independently verified integer witnesses.
function basis(R,idx,n){
 let m=idx.length+n,N=n+1,w=N+1,tab=new Float64Array((m+1)*w),bas=new Int32Array(m),non=new Int32Array(N),h=m*w;
 let M=2;for(let k of idx)M=Math.max(M,2+R[k*(n+1)]/D);
 for(let i=0;i<m;i++){bas[i]=i+N;let o=i*w;if(i<idx.length){let k=idx[i]*(n+1);for(let j=0;j<n;j++)tab[o+j]=R[k+j+1]/D;tab[o+n]=1;tab[o+N]=M-R[k]/D}else{tab[o+i-idx.length]=1;tab[o+N]=1}}
 for(let j=0;j<N;j++)non[j]=j;tab[h+n]=-1;let it=0;
 for(;it<350;it++){let col=-1,v=-1e-9;for(let j=0;j<N;j++)if(tab[h+j]<v){col=j;v=tab[h+j]}
  if(col<0)break;let rr=-1,t=1e100;for(let i=0;i<m;i++){let o=w*i;if(tab[o+col]>1e-11){let u=tab[o+N]/tab[o+col];if(u<t-1e-10||Math.abs(t-u)<=1e-10&&(rr<0||bas[i]<bas[rr])){t=u;rr=i}}}
  if(rr<0)return null;let o=rr*w,a=1/tab[o+col];for(let i=0;i<=m;i++)if(i!==rr){let d=i*w,v=tab[d+col];if(v===0)continue;let t=v*a;for(let j=0;j<=N;j++)if(j!==col)tab[d+j]-=tab[o+j]*t;tab[d+col]=-t}
  for(let j=0;j<=N;j++)if(j!==col)tab[o+j]*=a;tab[o+col]=a;let k=bas[rr];bas[rr]=non[col];non[col]=k;
 }
 if(it>=350)return null;let x=new Float64Array(n),cert=[];for(let i=0;i<m;i++)if(bas[i]<n)x[bas[i]]=tab[i*w+N];for(let j=0;j<N;j++){let r=non[j]-N;if(r>=0&&r<idx.length){let v=Math.max(0,Math.round(tab[h+j]*1e6));if(v>0&&Number.isSafeInteger(v))cert.push([idx[r],v])}}
 return {x,cert};
}
function checkCert(R,n,cert){
 let a=new Float64Array(n+1),abs=0;
 for(let [i,t] of cert){if(!(Number.isSafeInteger(t)&&t>=0))return false;let o=i*(n+1);for(let j=0;j<=n;j++){let w=t*R[o+j];abs+=Math.abs(w);if(!Number.isSafeInteger(w)||abs>=MAX)return false;a[j]+=w}}
 let p=a[0];for(let j=1;j<=n;j++)p+=Math.min(0,a[j]);return p>0;
}
function contract(G,nMax=8){let {flat:R,base,n}=G,L=new Int32Array(n),U=new Int32Array(n);U.fill(D);for(let it=0;it<nMax;it++){let delta=0;for(let k of base){let h=k*(n+1),v=R[h]*D;for(let j=0;j<n;j++){let a=R[h+j+1];v+=a*(a>0?L[j]:U[j])}ensure(Math.abs(v)<MAX,"contraction range");if(v>0)return null;for(let j=0;j<n;j++){let a=R[h+j+1];if(a>0){let u=L[j]+Math.ceil((-v)/a);if(u<U[j]){delta+=U[j]-u;U[j]=u}}else if(a<0){let l=U[j]+Math.floor((-v)/a);if(l>L[j]){delta+=l-L[j];L[j]=l}}}}if(!delta)break}return Array.from(L,(x,k)=>[x,U[k]])}
function oracle(G,limit){
 const {n,flat:R,grp}=G;let nodes=0,too=false;
 function rec(idx,used){if(++nodes>limit){too=true;return false}let res=basis(R,idx,n);if(!res)return false;if(checkCert(R,n,res.cert))return true;
  let pick=-1,max=1e-4,x=res.x;for(let i=0;i<grp.length;i++)if(!used.has(i)){let gap=Infinity;for(let op of grp[i]){let q=-Infinity;for(const k of op){let o=k*(n+1),z=R[o];for(let j=0;j<n;j++)z+=R[o+j+1]*x[j];q=Math.max(q,z)}gap=Math.min(gap,q);if(gap<=max)break}if(gap>max){max=gap;pick=i}}
  if(pick<0)return false;used.add(pick);for(let op of grp[pick])if(!rec(idx.concat(op),used)){used.delete(pick);return false}used.delete(pick);return true
 }
 return [rec(G.base,new Set()),nodes,too];
}
function walk(G,root,cap=200000,limit=150,end=100,onlog=0){
 let count=0,leaves=0,lp=0,depth=0,volume=0,pending=[],elo=0,st=Date.now();
 function visit(B,d){if(++count>cap)return false;depth=Math.max(depth,d);G.evaluate(B);let bb=contract(G);let ok=false,n=0;if(bb===null){ok=true;elo++}else{G.evaluate(B,bb);[ok,n]=oracle(G,limit);lp+=n}
  if(ok){leaves++;volume+=2**(-d)} if(onlog&&count%onlog===0)console.log('progress',count,leaves,lp,depth,volume.toFixed(7),(Date.now()-st)/1000);
  if(ok)return true;let k=0;for(let j=1;j<3;j++)if(B[j][1]-B[j][0]>B[k][1]-B[k][0])k=j;let [lo,hi]=B[k];if(hi-lo<=end){pending.push(B);return false}let mid=Math.floor((lo+hi)/2),a=B.slice(),b=B.slice();a[k]=[lo,mid];b[k]=[mid,hi];return visit(a,d+1)&&visit(b,d+1);
 }let ok=visit(root,0);return {ok,count,leaves,lp,depth,volume,elo,pending:pending.slice(0,1),sec:(Date.now()-st)/1000}
}

// Each row is the fixed d17 extractor's printed endpoint enclosure, in 10^(-7).
// case order (j,bits): (97,491) (97,495) (97,235) (97,239) (97,1007) (105,235) (97,747).
const raw=[[4641015,4641018,4226496,4226499,0,0,3691655,4641018,3750000,4582070,1250000,2500000,3480763,4641018,2500000,3750000,0,2500000],[4641015,4641018,4226496,4226499,0,0,4015537,4641018,3750000,4427093,3750000,5000000,3480763,4641018,2500000,3750000,0,2500000],[4641015,4641018,4226496,4226499,0,0,3480763,4641018,3750000,4674219,0,1250000,3480763,4641018,2500000,3750000,0,2500000],[4641015,4641018,4226496,4226499,0,0,3904057,4641018,3750000,4476654,2500000,3750000,3480763,4641018,2500000,3750000,0,2500000],[4641015,4641018,4226496,4226499,0,0,4015537,4641018,3750000,4427093,3750000,5000000,3480763,4641018,3750000,4852547,0,2500000],[4641015,4641018,4226496,4226499,0,0,4101012,4641018,3750000,4384415,5000000,6250000,3480763,4641018,2500000,3750000,0,2500000],[4641015,4641018,4226496,4226499,0,0,3480763,4641018,3750000,4674219,0,1250000,3480763,4641018,3750000,4852547,0,2500000]];
const Z=[[200861,268050,249900,485355,-100,250100],[200861,268050,374900,467522,-100,625100]]; // t_lo,t_hi,a_lo,a_hi,b_lo,b_hi; millionths, for current slots 0,1.
const NN=BigInt(D);ensure(3n*577350n**2n < NN**2n && 3n*577351n**2n > NN**2n,'reciprocal sqrt 3');
for(let b of raw)for(let i=0;i<2;i++){let o=i===0?12:6,[vl,vh,al,ah,bl,bh]=b.slice(o,o+6),[tl,th,aa,ab,ba,bb]=Z[i];
 ensure(tl>=0&&vl>=0&&3n*(10n*BigInt(tl))**2n<=BigInt(vl)**2n&&BigInt(vh)**2n<=3n*(10n*BigInt(th))**2n,'parent angular enclosure');
 ensure(10*aa<=al&&10*ab>=ah&&10*ba<=bl&&10*bb>=bh,'parent endpoint parameters');}
for(let mode=0;mode<3;mode++){let g=make(7,mode,{recenter:true,protected:true,cornerParent:Z.map(l=>l.slice(2)),special:[0,0,2]});let v=walk(g,[Z[0].slice(0,2),Z[1].slice(0,2),[2*T,2*T]],1000000,250,35);console.log(mode,v.count,v.leaves,v.lp,v.depth,v.elo,v.ok?0:1,JSON.stringify(v.pending));if(!v.ok)process.exitCode=1}
