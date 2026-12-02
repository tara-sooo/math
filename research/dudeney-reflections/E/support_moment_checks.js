function assert(ok,msg="assertion failed"){if(!ok)throw Error(msg)}

function dot(a,b){return a[0]*b[0]+a[1]*b[1]}

function add(a,b){return[a[0]+b[0],a[1]+b[1]]}

function scale(k,a){return[k*a[0],k*a[1]]}

function mat(A,v){return A.map(r=>dot(r,v))}

function same(a,b){return a.every((x,i)=>x===b[i])}

function sides(x0,y0,x1,y1,weights){
 const normals=[[0,-1],[1,0],[0,1],[-1,0]],supports=[-y0,x1,y1,-x0];
 return normals.map((n,j)=>({n,c:supports[j],ls:Array.isArray(weights[j])?weights[j]:[weights[j]]}))
}

function total(s){return s.ls.reduce((a,b)=>a+b,0)}

function flux(S){return S.reduce((a,e)=>add(a,scale(total(e),e.n)),[0,0])}

function moment(S){return S.reduce((a,e)=>a+total(e)*e.c,0)}

function sumVec(xs){return xs.reduce(add,[0,0])}

function test(){
 const I=[[1,0],[0,1]],R=[[0,1],[-1,0]],M=[[-1,0],[0,1]];
 const maps=[[R,[0,1],[3,0,1,2]],[M,[2,1],[0,3,2,1]],[I,[0,0],[0,1,2,3]]];
 let checked=0,nonzero=0,negative=0,zero=0,partial=0;
 for(let B=-8;B<=8;B++)for(let S=-8;S<=8;S++){
   const b=2*B,s=2*S,v=S,ab=3*S-2*B,bb=4*B-3*S,k=ab,at=S,ct=2*B-S,br=ct,cr=S,al=b;
   const T=[sides(0,0,1,2,[ab,[v,v],at,al]),sides(1,0,2,1,[bb,br,k,v]),sides(1,1,2,2,[k,cr,ct,v])];
   const Q=[sides(0,0,2,1,[[v,v],at,[bb,k],ab]),sides(0,1,1,2,[bb,v,k,br]),sides(1,1,2,2,[k,cr,ct,v])];
   const u=T.map(flux),z=Q.map(flux);
   assert(same(sumVec(u),[0,0])&&same(sumVec(z),[0,0]),"G1");
   let rhs=0;
   for(let i=0;i<3;i++){
     const [L,t,p]=maps[i];
     for(let j=0;j<4;j++){
       const e=T[i][j],f=Q[i][p[j]],Ln=mat(L,e.n);
       assert(same(Ln,f.n),"normal transport");
       assert(total(e)===total(f),"side total");
       assert(f.c===e.c+dot(t,Ln),"support transport");
     }
     assert(same(z[i],mat(L,u[i])),"closure transport");
     assert(moment(Q[i])-moment(T[i])===dot(t,z[i]),"piece moment");
     rhs+=dot(t,z[i]);
   }
   const mt=T.reduce((a,f)=>a+moment(f),0),ms=Q.reduce((a,f)=>a+moment(f),0);
   assert(mt===4*b&&ms===4*s,"target moment");
   assert(ms-mt===rhs&&rhs===4*(s-b),"global moment identity");
   // Shift both origins to c=(1/2,1/2). Doubled translations avoid fractions.
   const tR2=add(scale(2,maps[0][1]),add(mat(R,[1,1]),[-1,-1]));
   const tM2=add(scale(2,maps[1][1]),add(mat(M,[1,1]),[-1,-1]));
   assert(same(tR2,[0,0]));
   assert(same(tM2,[2,2]));
   assert(dot(tM2,z[1])===2*rhs,"centered identity");
   if(rhs!==0)nonzero++;
   const all=T.concat(Q).flatMap(p=>p.flatMap(e=>e.ls));
   if(all.some(x=>x<0))negative++;
   if(all.some(x=>x===0))zero++;
   if(T[0][1].ls.length===2&&Q[0][2].ls.length===2)partial++;
   checked++;
 }
 // Algebraic checks for pairs of axes. Integral scaled rational unit directions:
 // rotations (c/d,s/d) from Pythagorean triples; M axis m, reflection matrix / |m|^2.
 let axisCases=0,translationCases=0,glidePairs=0;
 const rotations=[[0,1,1],[0,-1,1],[-1,0,1],[3,4,5],[3,-4,5],[-3,4,5],[-3,-4,5],[5,12,13]];
 for(const [c,s,d] of rotations)for(const m of [[1,0],[0,1],[1,1],[1,-1],[2,1],[1,3]]){
   const [x,y]=m,den=x*x+y*y,MR=[[x*x-y*y,2*x*y],[2*x*y,y*y-x*x]],RR=[[c,-s],[s,c]],Ri=[[c,s],[-s,c]];
   const N=Ri.map(row=>[dot(row,[MR[0][0],MR[1][0]]),dot(row,[MR[0][1],MR[1][1]])]);
   const D=d*den;
   let n=[N[0][0]+D,N[1][0]];
   if(same(n,[0,0]))n=[N[0][1],N[1][1]+D];
   assert(!same(n,[0,0])&&same(mat(N,n),scale(D,n)),"relative reflection axis");
   const Rn=mat(RR,n);
   assert(x*Rn[1]-y*Rn[0]!==0,"distinct target axes");
   axisCases++;
   for(let tx=-3;tx<=3;tx++)for(let ty=-3;ty<=3;ty++)if(tx||ty){
     const t=[tx,ty],g13=dot(t,m),g23=dot(t,Rn);
     assert(g13!==0||g23!==0,"both relative reflections pure");
     if(g13!==0&&g23!==0)glidePairs++;
     translationCases++;
   }
 }
 return {signedSquareMotions:checked,nonzeroMomentDefect:nonzero,withNegativeLength:negative,withZeroLength:zero,withPartialSide:partial,relativeAxisCases:axisCases,nonzeroTranslationCases:translationCases,bothRelativeGlides:glidePairs};
}

console.log(JSON.stringify(test(),null,2));
