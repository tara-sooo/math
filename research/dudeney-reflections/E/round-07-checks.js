function check(){
  function assert(p,m){if(!p)throw Error(m);}
  let oddCases=0,oddAdmissible=0,evenCases=0;
  for(let j=1;j<=32;j++){
    let R=2*j+2,n=4*j+3;
    for(let p=0;p<=R;p++)for(let q=0;q<=R;q++)for(let b=0;b<=2;b++){
      oddCases++;
      if(p+2!==q+b)continue;
      let m=p+q+2-n-2*b;
      if(m<0)continue;
      if(q===R&&b===0&&m<2)continue;
      if(q===R&&b===1&&m<1)continue;
      oddAdmissible++;
    }
    for(let q=0;q<=2*j;q++)for(let B=0;B<=q;B++){
      evenCases++;
      assert(B!==2*q+1,"square-only tree");
    }
  }
  assert(oddAdmissible===0,"odd saturation");
  function mul(x,y,d){return[x[0]*y[0]+d*x[1]*y[1],x[0]*y[1]+x[1]*y[0]];}
  function neg(x){return[-x[0],-x[1]];}
  function independentQ(u,v){
    const x=u.flat(),y=v.flat();
    return x.some((a,i)=>x.some((b,j)=>a*y[j]!==b*y[i]));
  }
  let witnessPairs={};
  for(const [n,d,dirs,apothem2] of [
    [6,3,[[[2,0],[0,0]],[[1,0],[0,1]],[[-1,0],[0,1]]],[0,1]],
    [8,2,[[[2,0],[0,0]],[[0,1],[0,1]],[[0,0],[2,0]],[[0,-1],[0,1]]],[1,1]]
  ]){
    // all tangent vectors and radial midpoint-sum vectors are scaled by 2
    const choices=dirs.map(v=>[v,[mul(neg(v[1]),apothem2,d),mul(v[0],apothem2,d)]]);
    let count=0;
    for(let i=0;i<choices.length;i++)for(let j=i+1;j<choices.length;j++)
      for(const u of choices[i])for(const v of choices[j]){
        assert(independentQ(u,v),`dependent pair n=${n},i=${i},j=${j}`);count++;
      }
    witnessPairs[n]=count;
  }
  // Octagon vertex-axis slopes near y=0 and y=R/sqrt(2), in Q(sqrt(2)).
  const inner=[2,-2],outer=[-2,-2];
  const middleJump=[outer[0]-inner[0],outer[1]-inner[1]];
  const centerJump=inner.map(c=>2*c);
  assert(middleJump[0]===-4&&middleJump[1]===0,"middle jump");
  assert(centerJump[0]===4&&centerJump[1]===-4,"center jump");
  assert(middleJump[0]*centerJump[1]-middleJump[1]*centerJump[0]!==0,"rational jump ratio");
  const bounds=Array.from({length:16},(_,i)=>i+5).map(n=>({n,lower:1+Math.ceil(n/4)+(n%4===3?1:0)}));
  return{oddSaturationCandidates:oddCases,oddAdmissible,evenLocalCases:evenCases,translationWitnessPairs:witnessPairs,octagonSlopeJumps:{middle:middleJump,center:centerJump},bounds};
}
console.log(JSON.stringify(check(),null,2));
