// Two adjacent true square edges: forbid both source endpoint arms crossing, regardless of switch order.
// Standalone exact interval/Farkas verifier; Node 18+, no dependencies. Run: node this-file.mjs
"use strict";
const D=1000000,T=1000000,MAX=2**52;
function ensure(b,s){if(!b)throw Error(s)}
function bf(a,b){ensure(b>0n,"positive denominator");return a>=0n?a/b:-((-a+b-1n)/b)}
function bri(a,b=1n){return [Number(bf(a*BigInt(D),b)),Number(-bf(-a*BigInt(D),b))]}
function ag(t0,t1){if(t0===t1&&Math.abs(t0)===2*T)return [[-D/2,-D/2],t0>0?[866025,866026]:[-866026,-866025]];
 ensure(Number.isSafeInteger(t0)&&Number.isSafeInteger(t1)&&t0<=t1&&Math.abs(t0)<T&&Math.abs(t1)<T,"bad angular range");
 let a=BigInt(t0),b=BigInt(t1),h=BigInt(T),h2=h*h,m=BigInt(t0*t1<=0?0:Math.min(Math.abs(t0),Math.abs(t1))),M=BigInt(Math.max(Math.abs(t0),Math.abs(t1)));
 return [[bri(h2-M*M,h2+M*M)[0],bri(h2-m*m,h2+m*m)[1]],[bri(2n*h*a,h2+a*a)[0],bri(2n*h*b,h2+b*b)[1]]]; }
function make(sign,opt){
 const n=6,E=[0,1,2].map(i=>sign>>i&1?-1:1),d=[],dict=new Map();let mask=0;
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
 const ip=(p,q,k)=>p.map((v,i)=>add(ac(v),mul(minus(q[i],v),av(k)))),Y=S.slice(0,2).map((_,i)=>[av(2*i+1),av(2*i+2)]),PS=S.map(pc),f=(i,x)=>Padd(Y[i],step(M[i],Psub(x,PS[i]))),g=(i,x)=>Padd(PS[i],step(MT[i],Psub(x,Y[i]))),ins=x=>W.map((w,i)=>sub(dot(w,x),ac(i===0?0:times(half,H)))),inq=x=>[na(x[0]),sub(x[0],ac(one)),na(x[1]),sub(x[1],ac(one))],hb=(i,x)=>add(ac(C[i]),dot(inN[i],f(i,x)));
 let rows=[],rowIds=new Map();function row(p){let k=p.join(",");if(rowIds.has(k))return rowIds.get(k);let h=rows.length;rows.push(p);rowIds.set(k,h);return h}
 const base=[],grp=[],baseAdd=v=>base.push(...v.map(row)),altern=z=>[[z[0],z[1]],[na(z[0]),na(z[1])],[z[2],z[3]],[na(z[2]),na(z[3])]];
 // General (possibly maximal) actual arms of the common true source side; no ordering of preimages A,B.
 const aa=g(0,pc(Q[0])),bb=g(1,pc(Q[0])),u=g(0,pc(Q[1])),v=g(1,pc(Q[3]));for(let z of [aa,bb,u,v])baseAdd(ins(z));
 const A=ip(S[0],S[1],5),B=ip(S[1],S[0],6),xx=f(0,A),yy=f(1,B),eq=Psub(xx,yy);
 baseAdd([eq[0],na(eq[0]),eq[1],na(eq[1])]);baseAdd(inq(xx));
 // The two source preimages A,B are both actual owners on S; the cross images must also belong to Q.
 const z0=f(0,B),z1=f(1,A);baseAdd(inq(z0));baseAdd(inq(z1));
 baseAdd([na(ins(g(0,Y[1]))[2]),na(ins(g(1,Y[0]))[2])]);
 grp.push(altern([hb(0,bb),hb(0,v),hb(1,aa),hb(1,u)]).map(op=>op.map(row)));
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

let bad=0;for(let sign=0;sign<4;sign++){const g=make(sign,{recenter:true}),r=walk(g,[[-267950,267950],[-267950,267950],[0,0]],100000,90,60);console.log(sign,r.count,r.leaves,r.lp,r.depth,r.elo,r.ok?0:1,JSON.stringify(r.pending));bad+=r.ok?0:1;}if(bad)process.exitCode=1;
