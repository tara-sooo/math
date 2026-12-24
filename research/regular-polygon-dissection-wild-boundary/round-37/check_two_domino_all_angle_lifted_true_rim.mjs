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
function make(sign,chart,opt){
 const n=23,E=[0,1,2].map(i=>sign>>i&1?-1:1),d=[],dict=new Map();let mask=0;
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
 const av=k=>{let p=ac(opt.recenter?us(6+2*(k-1)):0);p[k]=opt.recenter?us(6+2*(k-1)+1):one;return p};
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
 let ps=[add(mul(plus(r,r),av(11)),ac(neg(r))),mul(H,av(12))],pt=[av(13),av(14)];baseAdd(ins(ps));for(let i=0;i<3;i++){baseAdd(inq(f(i,ps)));baseAdd(ins(g(i,pt)))}
 for(let a=0;a<arms.length;a++)for(let b=a+1;b<arms.length;b++){let i=arms[a],j=arms[b];if(i.v===j.v)continue;let z=[];for(let [u,v] of [[i,j],[j,i]])for(let p of [Y[v.v],v.p])z.push(dot(u.n,Psub(p,Y[u.v])));let ops=altern(z);if(!i.pure&&!j.pure&&i.h!==j.h)ops.push([z[0],z[2],...ins(g(i.v,j.p)),...ins(g(j.v,i.p))]);grp.push(ops.map(op=>op.map(row)))}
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
 let centers=rows.map(a=>a.reduce((p,v,j)=>j&&v?plus(p,times(v,half)):p,a[0]));let ids=rows.map(r=>Int32Array.from(r)),nn=n+3,N=d.length,L=new Float64Array(N),U=new Float64Array(N),CL=new Float64Array(N),CU=new Float64Array(N),DL=new Float64Array(3*N),DU=new Float64Array(3*N),flat=new Float64Array(rows.length*(nn+1));
 let typ=Int8Array.from(d,x=>x[0]),arg=Int32Array.from(d,x=>x[1]),brg=Int32Array.from(d,x=>x[2]),bits=new Uint8Array(N);
 for(let i=0;i<N;i++){let k=typ[i],a=arg[i],b=brg[i];bits[i]=k===0?0:k===1?(a<6?1<<(a>>1):0):k===3?bits[a]:bits[a]|bits[b];}
 function il(x,y,u,v){let p=x*u,q=x*v,r=y*u,s=y*v;if(Math.max(Math.abs(p),Math.abs(q),Math.abs(r),Math.abs(s))>=MAX)throw Error('interval product');return Math.floor(Math.min(p,q,r,s)/D)}
 function iu(x,y,u,v){return -il(-y,-x,u,v)}
 function evaluate(B,box){
  let iv=[],ivc=[],gd=[];let widths=[],act=0;for(let j=0;j<3;j++){let p=B[j],aa=ag(...p),bb=ag(p[0],p[0]),c=aa[0],s=aa[1],v0=D+c[0],v1=D+c[1];iv.push(...aa);ivc.push(...bb);widths[j]=p[1]-p[0];if(widths[j])act|=1<<j;
    gd.push([-iu(s[0],s[1],v0,v1),-il(s[0],s[1],v0,v1)],[il(c[0],c[1],v0,v1),iu(c[0],c[1],v0,v1)]);}
  if(opt.recenter){for(let i=0;i<n;i++){let a=box?box[i][0]:0,b=box?box[i][1]:D;iv.push([a,a],[b-a,b-a]);ivc.push([a,a],[b-a,b-a])}}
  for(let i=0;i<N;i++){let k=typ[i],a=arg[i],b=brg[i],l,u,cl,cu;
   if(k===0){l=cl=a;u=cu=b}else if(k===1){l=iv[a][0];u=iv[a][1];cl=ivc[a][0];cu=ivc[a][1]}else if(k===2){l=L[a]+L[b];u=U[a]+U[b];cl=CL[a]+CL[b];cu=CU[a]+CU[b]}else if(k===3){l=-U[a];u=-L[a];cl=-CU[a];cu=-CL[a]}else{l=il(L[a],U[a],L[b],U[b]);u=iu(L[a],U[a],L[b],U[b]);cl=il(CL[a],CU[a],CL[b],CU[b]);cu=iu(CL[a],CU[a],CL[b],CU[b]);}
   ensure(Math.max(-l,u,-cl,cu)<2**30,'value range');L[i]=l;U[i]=u;CL[i]=cl;CU[i]=cu;
   for(let j=0,ma=bits[i]&act;j<3&&ma>>>j;j++){if(!(ma>>j&1))continue;let t=3*i+j,la=3*a+j,lb=3*b+j,dl,du;if(k===1){dl=gd[a][0];du=gd[a][1]}else if(k===2){dl=DL[la]+DL[lb];du=DU[la]+DU[lb]}else if(k===3){dl=-DU[la];du=-DL[la]}else{
     dl=il(DL[la],DU[la],L[b],U[b])+il(L[a],U[a],DL[lb],DU[lb]);
     du=iu(DL[la],DU[la],L[b],U[b])+iu(L[a],U[a],DL[lb],DU[lb]);}
    ensure(Math.max(-dl,du)<2**30,'derivative range');DL[t]=dl;DU[t]=du;}
  }
  let cen=new Int32Array(n),sl=new Int32Array(3);for(let k=0;k<ids.length;k++){let aa=ids[k],o=k*(nn+1),c=centers[k],score=2*L[aa[0]],avsum=0,rads=0;for(let j=1;j<=n;j++){let v=aa[j],a=L[v],b=U[v],m=Math.floor((a+b)/2);cen[j-1]=m;score+=a;avsum+=m;rads+=Math.max(m-a,b-m);}
    let off=Math.floor((-avsum-rads)/2),low=L[c]+off,alt=2*low+avsum,slopes=0;
    for(let j=0;j<3;j++){let w=DL[3*c+j]*widths[j];ensure(Math.abs(w)<MAX,'derivative stretch');sl[j]=Math.floor(w/D);slopes+=sl[j];}
    let tilted=CL[c]+off,ascore=2*tilted+avsum+slopes,mode=0;if(alt>score){score=alt;mode=1;}if(ascore>score)mode=2;
    flat[o]=mode===2?tilted:mode===1?low:L[aa[0]];let sum=Math.abs(flat[o]);for(let j=1;j<=n;j++){flat[o+j]=mode?cen[j-1]:L[aa[j]];sum+=Math.abs(flat[o+j]);}for(let j=0;j<3;j++){flat[o+n+1+j]=mode===2?sl[j]:0;sum+=Math.abs(flat[o+n+1+j]);}ensure(sum*D<MAX,'integer row product budget');
  }
 }
 return {n:nn,base,grp,flat,evaluate,nodes:N,rows:rows.length};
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

// 0:AB, 1:AD, 2:exclusive C; third nonapex angular chart 6=C,9=BC,10=CD.
// Continuous h=tan(delta/2); whole ordinary double chart +/-30deg, single C +/-75deg.
let sig=Number(process.argv[2]),chart=Number(process.argv[3]);if(!Number.isInteger(sig)||sig<0||sig>7||![6,9,10].includes(chart))throw Error('usage: node script.mjs SIGN CHART');
let g=make(sig,chart,{protected:true,recenter:true,spec:[0,0]});let m=chart===6?767328:267950;let rr=walk(g,[[-267950,267950],[-267950,267950],[-m,m]],24000,350,80);console.log(sig,chart,g.nodes,g.rows,rr.count,rr.leaves,rr.lp,rr.depth,rr.elo,rr.ok?0:1,JSON.stringify(rr.pending));if(!rr.ok)process.exitCode=1;
