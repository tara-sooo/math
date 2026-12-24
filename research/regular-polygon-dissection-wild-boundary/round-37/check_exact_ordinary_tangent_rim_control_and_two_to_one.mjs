// Exact simultaneous positive/negative ordinary-tangent control, not a dissection.
// Run: node check_exact_ordinary_tangent_rim_control_and_two_to_one.mjs (no arguments or packages).
// All decisions are exact comparisons in Q(3^(1/4),sqrt(2)); decimals are display only.
"use strict";
const D=1000000,T=1000000,MAX=2**52;
function ensure(b,s){if(!b)throw Error(s)}
function bf(a,b){ensure(b>0n,"positive denominator");return a>=0n?a/b:-((-a+b-1n)/b)}
function bri(a,b=1n){return [Number(bf(a*BigInt(D),b)),Number(-bf(-a*BigInt(D),b))]}
function ag(t0,t1){if(t0===t1&&Math.abs(t0)===2*T)return [[-D/2,-D/2],t0>0?[866025,866026]:[-866026,-866025]];
 ensure(Number.isSafeInteger(t0)&&Number.isSafeInteger(t1)&&t0<=t1&&Math.abs(t0)<T&&Math.abs(t1)<T,"bad angular range");
 let a=BigInt(t0),b=BigInt(t1),h=BigInt(T),h2=h*h,m=BigInt(t0*t1<=0?0:Math.min(Math.abs(t0),Math.abs(t1))),M=BigInt(Math.max(Math.abs(t0),Math.abs(t1)));
 return [[bri(h2-M*M,h2+M*M)[0],bri(h2-m*m,h2+m*m)[1]],[bri(2n*h*a,h2+a*a)[0],bri(2n*h*b,h2+b*b)[1]]]; }
function make(sign,chart,opt){
 const n=13,E=[0,1,2].map(i=>sign>>i&1?-1:1),d=[],dict=new Map();let mask=0;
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
 const ih2=ct(707106,707107),is3=ct(577350,577351),Nout=i=>i<2?inN[i].map(neg):(chart===6?[ih2,ih2]:chart===9?[one,0]:[0,one]);
 const M=W.map(([a,b],i)=>{const c=us(2*i),s=us(2*i+1),[p,q]=Nout(i),u=minus(times(p,c),times(q,s)),v=plus(times(p,s),times(q,c)); return E[i]===1?[[plus(times(u,a),times(v,b)),minus(times(u,b),times(v,a))],[minus(times(v,a),times(u,b)),plus(times(v,b),times(u,a))]]:
 [[minus(times(u,a),times(v,b)),plus(times(u,b),times(v,a))],[plus(times(v,a),times(u,b)),minus(times(v,b),times(u,a))]]});
 const MT=M.map(m=>[[m[0][0],m[1][0]],[m[0][1],m[1][1]]]);
 const ac=t=>{let p=Array(n+1).fill(0);p[0]=t;return p};
 const ti=opt.rim,nei=ti===0?(E[0]===1?2:1):(E[2]===1?0:1),ph=pairs.findIndex(p=>p.includes(ti)&&p.includes(nei));
 ensure(ti===0||ti===2,'tangent only');let skip=new Set([2*ti+1,15,20,7+ph,16+ph,21,22,19]);for(let h=0;h<3;h++)if(h!==ph)skip.add(16+h);let idsK=[0];for(let k=1,j=0;k<=23;k++)idsK[k]=skip.has(k)?0:++j;
 const raw=k=>{let j=idsK[k];ensure(j>0,'independent coord');let p=ac(opt.recenter?us(6+2*(j-1)):0);p[j]=opt.recenter?us(6+2*(j-1)+1):one;return p;};
 const av=k=>{if(k===2*ti+1)return ac(one);if(k===21||k===22)return ac(0);if(k===19)return raw(10);if(k===15||k===20)return raw(2*ti+2);if(k===7+ph||k===16+ph){let x=raw(2*ti+2),u=mul(times(H,half),ti===0?x:sub(ac(one),x));return ti<nei?u:sub(ac(one),u);}if(k>=16&&k<=18)return raw(k-9);return raw(k);};
 const agu=(j,l,h)=>j!==ti?ag(l,h):(ti===0?[[866025,866026],[-D/2,-D/2]]:chart===10?[[866025,866026],[D/2,D/2]]:[[258819,258820],[965925,965926]]);
 const add=(a,b)=>a.map((v,i)=>plus(v,b[i])),na=a=>a.map(neg),mul=(k,a)=>a.map(v=>times(k,v)),sub=(a,b)=>add(a,na(b));
 const Padd=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],Psub=(a,b)=>[sub(a[0],b[0]),sub(a[1],b[1])],dot=(v,p)=>add(mul(v[0],p[0]),mul(v[1],p[1])),step=(B,p)=>B.map(w=>dot(w,p)),pc=p=>p.map(ac);
 const ip=(p,q,k)=>p.map((v,i)=>add(ac(v),mul(minus(q[i],v),av(k)))),Y=S.map((_,i)=>[av(2*i+1),av(2*i+2)]),PS=S.map(pc),f=(i,x)=>Padd(Y[i],step(M[i],Psub(x,PS[i]))),g=(i,x)=>Padd(PS[i],step(MT[i],Psub(x,Y[i]))),ins=x=>W.map((w,i)=>sub(dot(w,x),ac(i===0?0:times(half,H)))),inq=x=>[na(x[0]),sub(x[0],ac(one)),na(x[1]),sub(x[1],ac(one))],hb=(i,x)=>add(ac(C[i]),dot(inN[i],f(i,x)));
 let rows=[],rowIds=new Map();function row(p){let k=p.join(",");if(rowIds.has(k))return rowIds.get(k);let h=rows.length;rows.push(p);rowIds.set(k,h);return h}
 const base=[],grp=[],baseAdd=v=>base.push(...v.map(row)),altern=z=>[[z[0],z[1]],[na(z[0]),na(z[1])],[z[2],z[3]],[na(z[2]),na(z[3])]];
 if(opt.spec){for(let i=0;i<2;i++)if(opt.spec[i]){let k=[[1,0],[0,3]][i][opt.spec[i]-1],p=Psub(Y[i],pc(Q[k]));baseAdd([p[0],na(p[0]),p[1],na(p[1])]);}}
 for(let p of Y)baseAdd(inq(p));
 // Actual third cone chart; true C and angular B/C or C/D. Singleton chart excludes both other ordinary corners.
 for(let h of [1,3]){let v=ins(g(2,pc(Q[h]))).filter((_,k)=>k!==2);if((chart===9&&h===1)||(chart===10&&h===3))baseAdd(v);else grp.push(v.map(w=>[row(na(w))]));}
 if(chart===9||chart===10){let q=chart===9?[av(23),ac(0)]:[ac(0),av(23)],ids=chart===9?[1,2]:[0,2];for(let i of ids){let v=ins(g(i,q));grp.push(v.filter((_,k)=>k!==i).map(w=>[row(na(w))]));}}
  const bars=edges.map((e,i)=>e.map(k=>g(i,pc(Q[k]))));for(let b of bars.slice(0,2))for(let p of b)baseAdd(ins(p));
 const arms=[],norm=[];
 for(let h=0;h<3;h++){let [i,j]=pairs[h],xa=ip(S[i],S[j],7+h),xb=ip(S[i],S[j],16+h);baseAdd([sub(av(7+h),av(16+h))]);for(let [v,w,e,pure] of [[i,j,xb,false],[i,j,xa,true],[j,i,xa,false],[j,i,xb,true]]){let p=f(v,e);baseAdd(inq(p));let ax=W[3-v-w].map(neg),nv=M[v].map(row=>plus(times(row[0],ax[0]),times(row[1],ax[1])));arms.push({v,w,p,pure,h:E[v]*(w===(v+1)%3?1:-1),n:nv})}}
 let top=[av(10),ac(one)],topB=[av(19),ac(one)],right=[ac(one),av(15)],rightB=[ac(one),av(20)],bottom=[av(21),ac(0)],left=[ac(0),av(22)];
 baseAdd([sub(av(10),av(19)),sub(av(15),av(20))]);baseAdd(ins(g(2,pc(Q[2]))));
 // A sole actual tangent in the two-domino chart, normalized to the right side BC.
 if(opt.rim===0||opt.rim===2){
  let i=opt.rim, y=Y[i],corner=i===0?1:2,nb=i===0?(E[0]===1?2:1):(E[2]===1?0:1);
  let h=pairs.findIndex(p=>p.includes(i)&&p.includes(nb));ensure(h>=0,'tangent source pair');
  const eq=(u,v)=>[sub(u,v),sub(v,u)];
  baseAdd([...eq(y[0],ac(one)),...eq(av(15),y[1]),...eq(av(20),y[1]),...eq(av(7+h),av(16+h))]);
  let [a,b]=pairs[h],mark=ip(S[a],S[b],7+h),r0=g(i,pc(Q[corner]));baseAdd([...eq(mark[0],r0[0]),...eq(mark[1],r0[1])]);
  baseAdd(ins(g(i===0?2:0,y)));baseAdd(inq(f(nb,r0)));
 }
 let ps=[add(mul(plus(r,r),av(11)),ac(neg(r))),mul(H,av(12))],pt=[av(13),av(14)];baseAdd(ins(ps));for(let i=0;i<3;i++){baseAdd(inq(f(i,ps)));baseAdd(ins(g(i,pt)))}
 for(let a=0;a<arms.length;a++)for(let b=a+1;b<arms.length;b++){let i=arms[a],j=arms[b];if(i.v===j.v)continue;let z=[];for(let [u,v] of [[i,j],[j,i]])for(let p of [Y[v.v],v.p])z.push(dot(u.n,Psub(p,Y[u.v])));let ops=altern(z);if(!i.pure&&!j.pure&&i.h!==j.h&&!((i.v===0&&i.w===1&&j.v===1&&j.w===0)||(i.v===1&&i.w===0&&j.v===0&&j.w===1)))ops.push([z[0],z[2],...ins(g(i.v,j.p)),...ins(g(j.v,i.p))]);grp.push(ops.map(op=>op.map(row)))}
 // Every color owns one actual exclusive square corner in the two-edge domino.
 const txarms=[],trdef=[
 [0,1,pc(Q[0]),[0,one],-1,false,true,0],[0,1,bottom,[0,one],-1,true,true,0],[1,0,bottom,[0,one],1,false,false,0],
 [1,3,pc(Q[0]),[one,0],1,false,true,3],[1,3,left,[one,0],1,true,true,3],[0,0,left,[one,0],-1,false,false,3],
 [0,1,rightB,[negone,0],1,false,true,1],[0,1,right,[negone,0],1,true,true,1],
 [2,2,right,[negone,0],-1,false,true,1],[2,2,rightB,[negone,0],-1,true,true,1],
 [1,3,topB,[0,negone],-1,false,true,2],[1,3,top,[0,negone],-1,true,true,2],
 [2,2,top,[0,negone],1,false,true,2],[2,2,topB,[0,negone],1,true,true,2]];
 for(let [i,k,t,nv,hs,pure,acc,facet] of trdef){let y=g(i,pc(Q[k])),p=g(i,t),m=MT[i].map(v=>plus(times(v[0],nv[0]),times(v[1],nv[1])));baseAdd(ins(p));txarms.push({v:i,y,p,n:m,h:hs*E[i],pure,acc,facet})}
 for(let a=0;a<txarms.length;a++)for(let b=a+1;b<txarms.length;b++){let i=txarms[a],j=txarms[b];if(i.v===j.v)continue;let z=[];for(let [u,v] of [[i,j],[j,i]])for(let p of [v.y,v.p])z.push(dot(u.n,Psub(p,u.y)));let ops=altern(z),main=(i.v===0&&i.facet===0&&j.v===1&&j.facet===3)||(j.v===0&&j.facet===0&&i.v===1&&i.facet===3);
   if(!i.pure&&!j.pure&&!main){if(!(i.acc&&j.acc))continue;if(i.h!==j.h)ops.push([z[0],z[2],...inq(f(i.v,j.p)),...inq(f(j.v,i.p))]);}grp.push(ops.map(op=>op.map(row)))}
// Every witnessed true frontier point must land on a host side or another hull.
 function seamcmp(root,side,oper,others){let sep=side.map(p=>[na(p)]);for(let j of others)sep.push(oper(j));grp.push(sep.map(op=>op.map(row)))}
 const other=i=>[0,1,2].filter(k=>k!==i),blend=(p,q,a)=>Padd(p,Psub(q,p).map(x=>mul(a,x)));
 function trueSrc(i,q){let p=f(i,q);seamcmp(p,inq(p),j=>ins(g(j,p)),other(i))}
 function trueTgt(i,q){let p=g(i,q);seamcmp(p,ins(p),j=>inq(f(j,p)),other(i))}
 // Apex cannot fill a square interior, side, or 90 degree corner by its 60 degree true germ.
 for(let i=0;i<3;i++)grp.push(other(i).map(j=>ins(g(j,Y[i])).map(row)));

 for(let a of arms)for(let t=1;t<=4;t++){let p=blend(Y[a.v],a.p,ct(D*t/4));seamcmp(p,inq(p),j=>ins(g(j,p)),other(a.v))}
 for(let i of [0,1])if(!(opt.spec&&opt.spec[i]===(i===0?2:1))){let p=g(i,pc(Q[0]));grp.push(other(i).map(j=>inq(f(j,p)).map(row)))}
 for(let a of txarms){grp.push(other(a.v).map(j=>inq(f(j,a.y)).map(row)));for(let t=1;t<=4;t++){let p=blend(a.y,a.p,ct(D*t/4));seamcmp(p,ins(p),j=>inq(f(j,p)),other(a.v))}}
 // An arbitrary physical frontier point z in a tag cannot lie in ANY open material,
 // even when the proposed transport label differs from its known frontier label.
 // If f_i(z) is a strict interior point in the other host and misses both rival masks,
 // the whole neighborhood at f_i(z) is open i and its inverse is impossible.
 function allfront(tag,z,skip=-1){for(let i=0;i<3;i++)if(i!==skip){let p=tag?g(i,z):f(i,z);seamcmp(p,tag?ins(p):inq(p),j=>tag?inq(f(j,p)):ins(g(j,p)),other(i));}}
 for(let k=0;k<3;k++)for(let u=0;u<8;u++)allfront(0,blend(pc(S[k]),pc(S[(k+1)%3]),ct(u*D/8)));
 for(let k=0;k<4;k++)for(let u=0;u<8;u++)allfront(1,blend(pc(Q[k]),pc(Q[(k+1)%4]),ct(u*D/8)));
 for(let a of arms){allfront(1,a.p,a.v);allfront(1,blend(Y[a.v],a.p,half),a.v);}
 for(let a of txarms){allfront(0,a.p,a.v);allfront(0,blend(a.y,a.p,half),a.v);}
 for(let i=0;i<3;i++)allfront(1,Y[i],i);
 for(let a of txarms)allfront(0,a.y,a.v);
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
 // Shared BL has nonapex owners 0 and 1 in the ordinary charts. The opposite corner TR is then
 // >1/(160*sqrt(2)) from both whole 60-degree cones. If one apex equals BL, the only other
 // owner is nonapex while the apex's 60 degree cone can approach the diagonal: its finite
 // cutoff excludes a triangle of side >1/512 at TR (or just omit this extra constraint there).
 if(!(opt.spec&&(opt.spec[0]===2||opt.spec[1]===1))){
  const eps=ct(1953),oneM=minus(one,eps),rtQ=[[one,one],[oneM,one],[one,oneM]],p=rtQ.map(q=>g(2,pc(q)));
  for(let x of p)baseAdd(ins(x));
  // The two translated square-side rays and the diagonal hypotenuse: outward normals of this protected corner triangle.
  const vv=[[one,0],[0,one],[negone,negone]],edge=[0,0,1],ns=vv.map(nv=>MT[2].map(v=>plus(times(v[0],nv[0]),times(v[1],nv[1]))));
  for(let a of txarms)if(a.v!==2){let end=[a.y,a.p],ops=ns.map((nn,h)=>end.map(x=>na(dot(nn,Psub(x,p[edge[h]]))))),l=p.map(x=>dot(a.n,Psub(x,a.y)));ops.push(l,l.map(na));grp.push(ops.map(op=>op.map(row)))}
  // Both actual material tips 0,1 are protected in source, not arbitrary points.
  for(let i=0;i<2;i++){let s=PS[i],switches=S.map((w,k)=>k===i?w:w.map((a,t)=>plus(S[i][t],times(ct(D/16),minus(a,S[i][t]))))).map(pc),ops=ns.map((nn,h)=>switches.map(x=>na(dot(nn,Psub(x,p[edge[h]])))));for(let k=0;k<3;k++){let ed=switches[(k+1)%3];ops.push(p.map(x=>na(dot(W[k],Psub(x,ed)))))}grp.push(ops.map(op=>op.map(row)))}
 }
 // Every interior grid mark has some actual owner; consequently it is in at least one finite opposing mask.
 for(let h=1;h<8;h++)for(let k=1;k<8;k++){
  let q=pc([ct(D*h/8),ct(D*k/8)]);grp.push([0,1,2].map(i=>ins(g(i,q)).map(row)));
  if(h+k<8){let co=[8-h-k,h,k],p=pc([0,1].map(c=>S.reduce((v,z,i)=>plus(v,times(z[c],ct(co[i]*D/8))),0)));grp.push([0,1,2].map(i=>inq(f(i,p)).map(row)))}
 }
 // Two distinct mandatory images of the same point cannot both carry overlapping open sets.
 // Every interior mark z in tag h admits at most one label i for which its opposite image
 // is strictly inside the opposing host with BOTH other finite masks absent there.
 function invforced(h,i,p){
   let y=h?g(i,p):f(i,p),dest=(h?ins(y):inq(y)).map(a=>[na(a)]);
   for(let j of other(i))dest.push(h?inq(f(j,y)):ins(g(j,y)));
   return dest;
 }
 for(let h=1;h<8;h++)for(let k=1;k<8;k++){
  let v=[pc([ct(D*h/8),ct(D*k/8)])],co=[8-h-k,h,k];if(h+k<8)v.push(pc([0,1].map(j=>S.reduce((q,z,i)=>plus(q,times(z[j],ct(co[i]*D/8))),0))));
  for(let t=0;t<v.length;t++){let tag=1-t,G=Y.map((_,i)=>invforced(tag,i,v[t]));for(let [i,j] of pairs)grp.push(G[i].concat(G[j]).map(op=>op.map(row)))}
 }
 // Both whole-edge owners hold both nonapex endpoints on their maximizing side,
 // hence their bases lie outside the whole square (weak necessary inequalities).
 for(let i=0;i<2;i++)for(let q of Q)baseAdd([ins(g(i,pc(q)))[i]]);
 // Only an actually exclusive true-rim site can be a terminal: every other
 // site on a genuine frontier has a second actual owner even on a shared rim.
 // Keep the CLOSURES of the exact exclusive rim arms, recomputing their joint switch coordinates.
 function pureStops(tag,i,x){if(tag===1){
    if(i===0)return [[na(inq(x)[2]),sub(av(21),x[0])],[na(inq(x)[1]),sub(x[1],av(15))]];
    if(i===1)return [[na(inq(x)[0]),sub(av(22),x[1])],[na(inq(x)[3]),sub(x[0],av(10))]];
    return [[na(inq(x)[1]),sub(av(20),x[1])],[na(inq(x)[3]),sub(av(19),x[0])]];
   }
   let w=[];for(let h=0;h<3;h++){let [a,b]=pairs[h];if(i!==a&&i!==b)continue;let j=a+b-i,k=3-a-b,e=ip(S[a],S[b],(i===a?7:16)+h),dir=S[j].map((v,k)=>minus(v,S[i][k]));w.push([na(ins(x)[k]),dot(dir,Psub(x,e))]);}return w;
 }
 function chain(tag,i,z,d,forceNext){let p=tag?g(i,z):f(i,z),tt=1-tag,here=(tt?inq(p):ins(p)),pref=here.map(row);if(d<=1)return [pref];
   let ans=forceNext?[]:pureStops(tt,i,p).map(op=>pref.concat(op.map(row)));
   for(let j=0;j<3;j++)if(j!==i){for(let op of chain(tt,j,p,d-1,false))ans.push(pref.concat(op));}return ans;
 }
 // Pinned corners are strictly fractional edges: 60-degree triangle tip versus
 // a target solid angle at least 90, or a <=90-degree target corner versus a
 // nonapex source solid angle at least 180. They cannot be exclusive at the other end.
 for(let i=0;i<3;i++){grp.push(chain(0,i,PS[i],4,true));grp.push(chain(1,i,pc(Q[[1,3,2][i]]),4,true));}
 for(let i of [0,1])grp.push(chain(1,i,pc(Q[0]),4,true));
 for(let h=0;h<3;h++){let [i,j]=pairs[h];for(let k of [7+h,16+h])for(let v of [i,j])grp.push(chain(0,v,ip(S[i],S[j],k),3,false));}
 for(let [i,j,x] of [[0,2,right],[0,2,rightB],[1,2,top],[1,2,topB],[0,1,bottom],[0,1,left]])for(let v of [i,j])grp.push(chain(1,v,x,3,false));
 // Follow an exact 90/270 or 120/240 solid material germ. A reflex germ cannot
 // fit a polygon boundary; at a bivalent interior site the companion is its exact complement.
 const eqR=(a,b)=>[sub(a,b),sub(b,a)],eqPt=(p,q)=>[...eqR(p[0],q[0]),...eqR(p[1],q[1])];
 const pcross=(n,v)=>plus(times(n[0],v[0]),times(n[1],v[1]));
 const mv=(O,v)=>O.map(a=>pcross(a,v));
 function stopQ(i,deg,p,ray){let op=[];if(deg===90){let cix=[1,3,2][i];op.push(eqPt(p,pc(Q[cix])));}
  // A is shared and has angle 90. BC's only switch is the original tangent 60+120.
  // A target ordinary 90/120 germ cannot lie on a whole square side.
  for(let [k,a,b,owners,nv] of [[1,right,rightB,[0,2],[one,0]],[2,top,topB,[1,2],[0,one]]]){
    if(!owners.includes(i)||k===1&&(deg===90||i!==(opt.rim===0?2:0)))continue;
    for(let v of ray){let t=pcross(nv,v);op.push([...eqPt(p,a),...eqPt(a,b),ac(t),ac(neg(t))]);}
  }return op;
 }
 function stopS(i,deg,p,ray){let op=[];for(let h=0;h<3;h++){let [a,b]=pairs[h];if(a!==i&&b!==i)continue;
    if(h===opt.tanpair&&deg!==90)continue;let s1=ip(S[a],S[b],7+h),s2=ip(S[a],S[b],16+h),nv=W[3-a-b];
    for(let v of ray){let t=pcross(nv,v);op.push([...eqPt(p,s1),...eqPt(s1,s2),ac(t),ac(neg(t))]);}
   }return op;
 }
 function fan(tag,i,z,ray,deg,reflex,depth,forceInt){let p=tag?g(i,z):f(i,z),rr=ray.map(v=>mv(tag?MT[i]:M[i],v)),t=1-tag;
   let pref=(t?inq(p):ins(p)).map(row);if(depth<1)return [pref];
   let ops=reflex||forceInt?[]:(t?stopQ(i,deg,p,rr):stopS(i,deg,p,rr)).map(v=>pref.concat(v.map(row)));
   let j=(i+1)%3,k=(i+2)%3,own=v=>t?ins(g(v,p)):inq(f(v,p));ops.push(pref.concat(own(j).map(row),own(k).map(row)));
   for(let v of [j,k])for(let op of fan(t,v,p,rr,deg,!reflex,depth-1,false))ops.push(pref.concat(op));
   return ops;
 }
 if(opt.rim===0||opt.rim===2){let i=opt.rim,h=i===0?(E[0]===1?2:1):(E[2]===1?0:1),k=3-i-h,oth=i===0?2:0;
  opt.tanpair=pairs.findIndex(p=>p.includes(i)&&p.includes(h));
  let e=S[h].map((v,j)=>minus(v,S[i][j])),nh=W[k].map(neg),w=g(i,pc(Q[i===0?1:2]));
  let qi= i===2 || h===1 || chart!==6;
  let tr=i===0?[[0,one],[neg(rt2),neg(half)]]:[[0,negone],[neg(rt2),half]];
  let ri=i===2||chart===10;
  grp.push(fan(0,h,w,[e,nh],90,false,opt.fD||3,qi));
  grp.push(fan(1,oth,Y[i],tr,120,false,opt.fD||3,ri));
 }
 // Exploratory positive-margin conditions ONLY for producing a faithful finite-control candidate,
 // not used to prove the whole ordinary-tangent family. Q and S have unit normals.
 if(opt.sep){let ep=ac(ct(opt.sep));
  for(let i=0;i<3;i++)if(i!==ti)baseAdd(inq(Y[i]).map(v=>add(v,ep)));baseAdd([add(na(Y[ti][1]),ep),add(sub(Y[ti][1],ac(one)),ep)]);
  baseAdd(ins(ps).map(v=>add(v,ep)));baseAdd(inq(pt).map(v=>add(v,ep)));
  for(let v of [av(7),av(8),av(9),av(16),av(17),av(18),av(10),av(19),av(15),av(20)])baseAdd([add(na(v),ep),add(sub(v,ac(one)),ep)]);
  const sMiss=(i,u)=>baseAdd([add(ins(u)[i],ep)]),qMiss=(i,u)=>{for(let e of (i===0?[3]:i===1?[1]:[0,2]))baseAdd([add(inq(u)[e],ep)])};
  for(let a of arms){qMiss(a.v,a.p);qMiss(a.v,Y[a.v]);}for(let a of txarms){sMiss(a.v,a.y);sMiss(a.v,a.p);}
  const eg=g(ti,pc(Q[ti===0?1:2])),qp=f(nei,eg),sq=g(ti===0?2:0,Y[ti]);
  if(ti===2||nei===1||chart!==6)baseAdd(inq(qp).map(v=>add(v,ep)));if(ti===2||chart===10||opt.avoidres)baseAdd(ins(sq).map(v=>add(v,ep)));
 } return {n,base,grp,dag:d,indices:rows.map(r=>Int32Array.from(r))};}

const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b!==0n){let r=a%b;a=b;b=r;}return a;};
const F0={c:Array(8).fill(0n),q:1n},F1={c:[1n,0n,0n,0n,0n,0n,0n,0n],q:1n};
function normf(c,q){ensure(q!==0n,'zero denominator');if(q<0n){q=-q;c=c.map(x=>-x);}let g=q;for(let v of c){if(g===1n)break;g=gcd(g,v);}if(g>1n){q/=g;c=c.map(x=>x/g);}if(c.every(v=>v===0n))return F0;return {c,q};}
function ff(x,q=1n,k=0){if(x===0n)return F0;let c=Array(8).fill(0n);c[k]=x;return normf(c,q);}
const negf=x=>x===F0?F0:({c:x.c.map(v=>-v),q:x.q});
function plusf(x,y){if(x===F0)return y;if(y===F0)return x;if(x.q===y.q)return normf(x.c.map((v,i)=>v+y.c[i]),x.q);let t=gcd(x.q,y.q),p=y.q/t,r=x.q/t;return normf(x.c.map((v,i)=>v*p+y.c[i]*r),x.q*p);}
const minusf=(x,y)=>plusf(x,negf(y));
function mulf(x,y){if(x===F0||y===F0)return F0;if(x===F1)return y;if(y===F1)return x;let c=Array(8).fill(0n);for(let i=0;i<8;i++)if(x.c[i])for(let j=0;j<8;j++)if(y.c[j]){let h=(i&3)+(j&3),e=(i^j)&4;let a=x.c[i]*y.c[j];if(h>=4)a*=3n;if((i&j)&4)a*=2n;c[e+(h&3)]+=a;}return normf(c,x.q*y.q);}
function conjf(x,ty){return {c:x.c.map((v,i)=>(ty===0?(i&4):ty===1?(i&1):(i&2))?-v:v),q:x.q};}
function invf(x){ensure(x!==F0,'inverse 0');let a=conjf(x,0),b=mulf(x,a),c=conjf(b,1),d=mulf(b,c),e=conjf(d,2),f=mulf(d,e);ensure(f.c.slice(1).every(a=>a===0n)&&f.c[0]!==0n,'field norm not rational');return mulf(mulf(mulf(a,c),e),ff(f.q,f.c[0]));}
function iroot(k,n){let lo=0n,hi=1n;while(hi**k<=n)hi*=2n;while(hi-lo>1n){let m=(hi+lo)/2n;if(m**k<=n)lo=m;else hi=m;}return lo;}
let brackets=new Map();
function fieldsign(x){if(x===F0)return 0;if(x.c.slice(1).every(v=>v===0n))return x.c[0]>0n?1:-1;
 for(let bits of [96,192,384,768]){if(!brackets.has(bits)){let D=1n<<BigInt(bits),h=iroot(4n,3n*D**4n),s=iroot(2n,2n*D**2n);let b=[];for(let i=0;i<8;i++){let p=BigInt(i&3),j=BigInt((i>>2)&1),pow=4n-p-j;b.push([h**p*s**j*D**pow,(h+1n)**p*(s+1n)**j*D**pow]);}brackets.set(bits,b);}
  let b=brackets.get(bits),lo=0n,hi=0n;for(let i=0;i<8;i++){let q=x.c[i];lo+=q*(q<0n?b[i][1]:b[i][0]);hi+=q*(q<0n?b[i][0]:b[i][1]);}if(lo>0n)return 1;if(hi<0n)return -1;
 }throw Error('sign undecided');}
function exactMatrix(G,opt){let d=G.dag,out=[],root=new Map([[1732050,ff(1n,1n,2)],[1316074,ff(1n,1n,1)],[759835,ff(1n,3n,3)],[707106,ff(1n,2n,4)],[577350,ff(1n,3n,2)]]);
 let iv=[ff(1n,2n,2),ff(-1n,2n)];for(let [p,q] of [[-267n,1000n],[-6n,25n]])iv.push(ff(q*q-p*p,q*q+p*p),ff(2n*p*q,q*q+p*p));for(let i=0;i<G.n;i++)iv.push(F0,F1);
 for(let [k,a,b] of d){if(k===0){let v=a===b?ff(BigInt(a),1000000n):root.get(a);ensure(v!==undefined,'unknown exact scalar '+a);out.push(v);}else if(k===1)out.push(iv[a]);else if(k===2)out.push(plusf(out[a],out[b]));else if(k===3)out.push(negf(out[a]));else out.push(mulf(out[a],out[b]));}
 return out;}
function solveField(G,M,rows){let n=G.n;let L=rows.map(k=>{let a=G.indices[k];return [...Array.from(a.slice(1),u=>M[u]),negf(M[a[0]])];});ensure(L.length===n,'square rank');for(let j=0;j<n;j++){let k=j;while(k<n&&L[k][j]===F0)k++;ensure(k<n,'singular exact matrix at '+j);[L[j],L[k]]=[L[k],L[j]];let u=invf(L[j][j]);for(let r=j;r<=n;r++)L[j][r]=mulf(L[j][r],u);
  for(let k=0;k<n;k++)if(k!==j&&L[k][j]!==F0){let a=L[k][j];for(let r=j;r<=n;r++)L[k][r]=minusf(L[k][r],mulf(a,L[j][r]));}
 }return L.map(r=>r[n]);}
function validateField(G,M,x){let sg=[];for(let r of G.indices){let p=M[r[0]];for(let j=0;j<x.length;j++)if(M[r[j+1]]!==F0)p=plusf(p,mulf(M[r[j+1]],x[j]));sg.push(fieldsign(p));}
 let failedB=G.base.filter(k=>sg[k]>0),failedG=[];for(let i=0;i<G.grp.length;i++)if(!G.grp[i].some(op=>op.every(k=>sg[k]<=0)))failedG.push(i);let cube=x.flatMap((v,j)=>(fieldsign(v)<0||fieldsign(minusf(v,F1))>0)?[j]:[]);
 console.log('rows,zeros,base,groups',sg.length,sg.filter(a=>!a).length,G.base.length,G.grp.length,'violations',JSON.stringify(failedB.slice(0,12)),failedG.length,JSON.stringify(failedG.slice(0,12)),JSON.stringify(cube));
 return !failedB.length&&!failedG.length&&!cube.length;}
function approxF(x){let D=2n**120n;let hh=3**.25,s=Math.SQRT2;let p=x.c.reduce((a,b,i)=>a+Number(b*D/x.q)/Number(D)*hh**(i&3)*s**((i>>2)&1),0);return p;}
const G=make(1,9,{protected:true,recenter:true,spec:[0,0],rim:0,fD:4,sep:1,avoidres:true}), M=exactMatrix(G), rr=[81,52,200,89,87,197,93,147,4805,7117,232,888,17], xx=solveField(G,M,rr);console.log('coord',xx.map(approxF)); const good=validateField(G,M,xx);ensure(good,'exact conditions failed');
function physicalGeometry(xx){
 const H=ff(1n,1n,1),r=ff(1n,3n,3),sq=ff(1n,1n,2),h=ff(1n,2n),a=mulf(sq,h),
 S=[[F0,H],[negf(r),F0],[r,F0]],Q=[[F0,F0],[F1,F0],[F1,F1],[F0,F1]],
 W=[[F0,negf(F1)],[a,h],[negf(a),h]],NN=[[F0,negf(F1)],[negf(F1),F0],[F1,F0]],
 Y=[[F1,xx[0]],[xx[1],xx[2]],[xx[3],xx[4]]],
 uv=[[a,negf(h)]];for(let [p,q] of [[-267n,1000n],[-6n,25n]])uv.push([ff(q*q-p*p,q*q+p*p),ff(2n*p*q,q*q+p*p)]);
 const add=plusf,sub=minusf,m= mulf,n=negf,P=(k,p)=>p.map(a=>m(k,a)),A=(p,q)=>p.map((a,j)=>add(a,q[j])),B=(p,q)=>p.map((a,j)=>sub(a,q[j])),dot=(p,q)=>add(m(p[0],q[0]),m(p[1],q[1])),
 OO=W.map(([a,b],i)=>{const [co,si]=uv[i],[p,q]=NN[i],u=sub(m(p,co),m(q,si)),v=add(m(p,si),m(q,co));return i!==0?[[add(m(u,a),m(v,b)),sub(m(u,b),m(v,a))],[sub(m(v,a),m(u,b)),add(m(v,b),m(u,a))]]:
 [[sub(m(u,a),m(v,b)),add(m(u,b),m(v,a))],[add(m(v,a),m(u,b)),sub(m(v,b),m(u,a))]]});
 function go(tag,i,z){let M=OO[i];if(tag)M=[[M[0][0],M[1][0]],[M[0][1],M[1][1]]];let d=B(z,(tag?Y:S)[i]);return A((tag?S:Y)[i],M.map(p=>dot(p,d)));}
 function slack(tag,z){return tag?[z[0],z[1],sub(F1,z[0]),sub(F1,z[1])]:[z[1],sub(m(h,H),dot(W[1],z)),sub(m(h,H),dot(W[2],z))];}
 function clip(poly,fn){if(!poly.length)return [];let f=poly.map(fn),s=f.map(fieldsign),R=[];for(let j=0;j<poly.length;j++){let k=(j+1)%poly.length,p=poly[j],q=poly[k];if(s[j]>=0)R.push(p);if(s[j]*s[k]<0)R.push(A(p,P(m(f[j],invf(sub(f[j],f[k]))),B(q,p))));}return R;}
 function area2(poly){let s=F0;for(let j=0;j<poly.length;j++){let [x,y]=poly[j],[u,v]=poly[(j+1)%poly.length];s=add(s,sub(m(x,v),m(y,u)));}return s;}
 function completeCover(tag){let numF=tag?3:4,pg=tag?Q:S,done=0,fail=0,positive=[];for(let c=0;c<numF**3;c++){let pp=pg,k=c;for(let i=0;i<3;i++){let side=k%numF;k=Math.floor(k/numF);pp=clip(pp,z=>n(slack(1-tag,go(tag,i,z))[side]));}
  let s=fieldsign(area2(pp));ensure(s>=0,'negative clipped orientation');if(s!==0){fail++;positive.push(c);}done++;}
 console.log('full one-site cover',tag,'facet systems',done,'uncovered open cells',fail,positive.slice(0,16));return !fail;}
 function obstruction(){const z=[ff(1n,5n),ff(8n,25n)],ep=ff(1n,100n),ins=(tag,p)=>slack(tag,p).every(s=>fieldsign(sub(s,ep))>0),out=(tag,p)=>slack(tag,p).findIndex(s=>fieldsign(add(s,ep))<0);ensure(ins(0,z),'root disk outside S');
 let p=go(0,1,z),q=go(0,2,z);ensure(ins(1,p)&&ins(1,q),'target disks fail');
 let blockers=[];for(let [i,a] of [[1,p],[2,q]])for(let j=0;j<3;j++)if(i!==j){let b=go(1,j,a),u=out(0,b);ensure(u>=0,'rival not outside');blockers.push([i,j,u]);}
 let l=B(p,q);ensure(fieldsign(sub(dot(l,l),m(ff(4n),m(ep,ep))))>0,'target disks overlap');
 console.log('moving positive Hall deficit at source (1/5,8/25), radius 1/100; inverse blockers',JSON.stringify(blockers));}
 return {S,Q,Y,go,slack,clip,area2,completeCover,obstruction};
}
const PG=physicalGeometry(xx);ensure(PG.completeCover(0)&&PG.completeCover(1),'one-site noncover');PG.obstruction();