// Append to check_exact_ordinary_tangent_rim_control_and_two_to_one.mjs in the same Node script; see the companion note.

function continuousRims(pg,X,print=true){const {S,Q,Y,go,slack}=pg, plus=(p,q)=>p.map((v,k)=>plusf(v,q[k])),minus=(p,q)=>p.map((v,k)=>minusf(v,q[k])),scale=(c,p)=>p.map(v=>mulf(c,v)),blend=(p,q,t)=>plus(p,scale(t,minus(q,p))),cmp=(a,b)=>fieldsign(minusf(a,b));
 let route=[];const join=(t,i,k,p,q)=>route.push({t,i,k,p,q}); // i=-1 is true host edge; k identifier for output.
 for(let t=0;t<2;t++){let h=t?Q:S;for(let j=0;j<h.length;j++)join(t,-1,j,h[j],h[(j+1)%h.length]);}
 const frac01=mulf(mulf(ff(1n,2n),ff(1n,1n,1)),X[0]),us=[frac01,X[5],X[6]],pair=[[0,1],[0,2],[1,2]];
 for(let h=0;h<3;h++){let [j,k]=pair[h],w=blend(S[j],S[k],us[h]);for(let i of [j,k])join(1,i,h,go(0,i,S[i]),go(0,i,w));}
 let top=[X[7],F1],right=Y[0];for(let [i,h,a,b] of [[0,0,Q[0],Q[1]],[1,3,Q[0],Q[3]],[0,1,Q[1],right],[2,1,right,Q[2]],[1,2,Q[3],top],[2,2,top,Q[2]]])join(0,i,h,go(1,i,a),go(1,i,b));
 let ct=0,counts=[0,0,0,0],bad=[];
 for(let R of route){let {t,i:owner,k,p,q}=R;for(let i=0;i<3;i++){
  let y=[go(t,i,p),go(t,i,q)];let inOpp=y.map(w=>slack(1-t,w)),rr=[0,1,2].filter(j=>j!==i),ss=rr.map(j=>y.map(w=>slack(t,go(1-t,j,w))));
  let length=ss[0][0].length;for(let jb=0;jb<length;jb++)for(let kb=0;kb<length;kb++){ct++;
   let at=inOpp.map((ar,h)=>[...ar,negf(ss[0][h][jb]),negf(ss[1][h][kb])]);
   let lo=F0,hi=F1,ok=true;for(let b=0;b<at[0].length;b++){let l=at[0][b],r=at[1][b],u=fieldsign(l),v=fieldsign(r);
   if(u<=0&&v<=0){ok=false;break}if(u>0&&v>0)continue;let w=mulf(l,invf(minusf(l,r)));if(u<=0){if(cmp(w,lo)>0)lo=w;}else if(cmp(w,hi)<0)hi=w;if(cmp(lo,hi)>=0){ok=false;break;}}
   if(ok){let t0=mulf(ff(1n,2n),plusf(lo,hi));counts[(owner<0?0:2)+t]++;if(bad.length<80)bad.push([t,owner,k,i,jb,kb,approxF(lo),approxF(hi),approxF(t0)]);}
  }
 }}
 console.log('continuous frontier-purity policies',ct,'bad cells true-S/true-Q/mapped-in-S/mapped-in-Q',counts,JSON.stringify(bad.slice(0,5)));return [counts,bad];
}
const [CC,CB]=continuousRims(PG,xx);ensure(String(CC)==='0,0,2,1','unexpected continuum frontier counts');
const zAB=PG.go(1,0,[ff(1n,4n),F0]),qAB=PG.go(0,2,zAB),er=ff(1n,10n);
ensure(PG.slack(1,qAB).every(a=>fieldsign(minusf(a,er))>0),'foreign image not deeply interior');
for(const i of [0,1])ensure(PG.slack(0,PG.go(1,i,qAB)).some(a=>fieldsign(plusf(a,er))<0),'foreign image not protected from rival');
console.log('inverse AB quarter-point, different slot 2, protected open disk radius 1/10');
