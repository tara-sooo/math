function verify(){
  const assert=(p,m)=>{if(!p)throw Error(m)};
  // Arithmetic proof itself bounds n by 4t <=16. Enumerate exactly that bound.
  const counts={};let cases=0;
  for(let n=5;n<=16;n++)for(let t=1;t<=4;t++)for(let s=0;s<=4;s++){
    cases++;
    if((4*t+n*s)%(2*n)===0){
      (counts[n]??=[]).push([t,s]);
      assert(n===6||n===8||n===12||n===16,"unexpected order");
      if(n===6||n===12)assert(t===3,"triple");
      if(n===16)assert(t===4&&s%2===1,"quadruple odd");
      if(n===8)assert(t===2&&s%2===1||t===4&&s%2===0,"octagon");
    }
  }
  // Chord length squares in Q(sqrt 2), normalized by R².
  const chords=[[2,-1],[2,0],[2,1],[4,0]];
  const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
  const isSquare=n=>{for(let i=0;i*i<=n;i++)if(i*i===n)return true;return false;};
  let pairs=0,ratios=[];
  for(let i=0;i<chords.length;i++)for(let j=i+1;j<chords.length;j++){
    const [a,b]=chords[i],[c,d]=chords[j];pairs++;
    if(a*d===b*c){
      const g=gcd(a,c),p=a/g,q=c/g;
      ratios.push({i:i+1,j:j+1,squaredRatio:[p,q]});
      assert(!(isSquare(p)&&isSquare(q)),"rational ratio of distinct chord lengths");
    }
  }
  // Triangle radial strict inequality reduces to sqrt(3)<7/4.
  assert(3*16<49,"triangle bound");
  return {chargeCases:cases,survivingSmallCharges:counts,distinctOctagonChordPairs:pairs,rationalSquaredRatios:ratios,triangleBound:"3 < 49/16"};
}
console.log(JSON.stringify(verify(),null,2));
