function runChecks(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 let strip=0,strict=0;
 for(let b=1;b<=12;b++)for(let u=-20;u<=20;u++)for(let x=-20;x<=20;x++){
  const U=BigInt(u),X=BigInt(x),B=BigInt(b),a=U-X;
  const j=a/B+(a%B>0n?1n:0n);
  const y=X+j*B;
  assert(U<=y&&y<=U+B,"strip cover");
  if(U<y&&y<U+B){strict++;assert(X+(j-1n)*B<=U&&X+(j+1n)*B>=U+B,"strip disjoint");}
  strip++;
 }
 let graphs=0,connected=0,cycle=0;
 for(let p=1;p<=3;p++)for(let q=1;q<=3;q++){
  for(let code=0;code<3**(p*q);code++){
   let n=code,edges=0;const D=Array(p+q).fill(0),N=Array.from({length:p+q},()=>[]);
   for(let i=0;i<p;i++)for(let j=0;j<q;j++){
    const m=n%3;n=Math.floor(n/3);edges+=m;D[i]+=m;D[p+j]+=m;
    if(m){N[i].push(p+j);N[p+j].push(i);}
   }
   graphs++;
   assert(D.slice(0,p).reduce((s,d)=>s+d,0)===edges,"P degrees");
   assert(D.slice(p).reduce((s,d)=>s+d,0)===edges,"S degrees");
   const seen=new Set([0]),todo=[0];
   while(todo.length){for(const j of N[todo.pop()])if(!seen.has(j)){seen.add(j);todo.push(j);}}
   if(seen.size===p+q){connected++;assert(edges+1>=p+q,"rank");}
   if(D.every(x=>x>=2)){cycle++;assert(edges+1-p-q>=1,"corner-free cycle");}
  }
 }
 let local=0;
 function compositions(total,left,list,fn){
  if(left===1){if(total>0)fn([...list,total]);return}
  for(let x=1;x<=total-left+1;x++)compositions(total-x,left-1,[...list,x],fn)
 }
 for(let d=3;d<=6;d++)compositions(24,d,[],angles=>{
  const cv=angles.filter(a=>a<12).length,rf=angles.filter(a=>a>12).length,fl=angles.filter(a=>a===12).length;
  const C=cv===d?1:0,F=fl;
  assert(rf+fl<=1,"one large sector");
  assert(cv===rf+d-2+2*C+F,"cc formula");
  assert(angles.filter(a=>a!==12).reduce((s,a)=>s+12-a,0)===12*(d-2),"turn formula");
  local++;
 });
 return {stripCases:strip,strictStripCases:strict,finiteMultigraphs:graphs,connectedMultigraphs:connected,minDegreeTwoMultigraphs:cycle,localInteriorAngleCompositions:local};
}
console.log(JSON.stringify(runChecks(),null,2));
