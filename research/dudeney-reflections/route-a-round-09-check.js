// Exact arithmetic and finite necessary-color checks for A40/A43. Run: node route-a-round-09-check.js
function verify() {
  const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
  const N=80, bound=4160;
  const heights=[];
  for(let i=1;i<=64;i++){let h=0;while(i*i+(h+1)*(h+1)<=bound)h++;heights.push(h);}
  const sum=heights.reduce((a,b)=>a+b,0);
  assert(heights.every((h,j)=>h>0&&(j+1)**2+h*h<=bound),"rectangle containment");
  assert(4*sum>2*N*N,"area strict");
  const perms=a=>a.length===0?[[]]:a.flatMap((v,i)=>a.indexOf(v)===i?perms(a.filter((_,j)=>j!==i)).map(p=>[v,...p]):[]);
  const C=3, isC=t=>t.some(v=>v[1]===C);
  const match=(a,b)=>[b,[b[1],b[0]]].some(c=>a.every((v,i)=>v[1]===c[i][1]&&v[0]!==c[i][0]));
  const pairable=t=>{
    if(!t.length)return true;
    return t.slice(1).some((v,j)=>match(t[0],v)&&pairable(t.slice(1).filter((_,k)=>k!==j)));
  };
  const ep=(id,color)=>[id,color];
  const side=(s,i)=>[s[i],s[(i+1)%4]];
  function rooted(s,rows,rs){
    return rows.flatMap((i,j)=>[[ep("S"+i,s[i]),ep("r"+i,rs[j])],[ep("r"+i,rs[j]),ep("S"+((i+1)%4),s[(i+1)%4])]]);
  }
  function shorts(f,pair){
    return [[ep("l"+f+"a",pair[0]),ep("f"+f,f)],[ep("f"+f,f),ep("l"+f+"b",pair[1])]];
  }
  const stats={F1_virtual:0,F2_virtual:0,F2_unit_shorts:0};
  for(const s of perms([1,2,3,3])){
    for(const rs of perms([0,1,2])){
      const t=rooted(s,[1,2,3],rs).concat(shorts(C,side(s,0))).filter(isC);
      stats.F1_virtual++;assert(!pairable(t),"F1 surviving C-terminal pairing");
    }
    for(const x of [0,1,2])for(const rs of perms([0,1,2].filter(v=>v!==x)))for(const assign of [[0,2],[2,0]]){
      const rows=rooted(s,[1,3],rs);
      const u=side(s,assign[0]),v=side(s,assign[1]);
      stats.F2_virtual++;
      assert(!pairable(rows.concat(shorts(C,u),shorts(x,v)).filter(isC)),"F2 virtual surviving pairing");
      if(!u.includes(C)||!v.includes(x))continue;
      const a=u[u[0]===C?1:0],b=v[v[0]===x?1:0];
      assert(a!==b,"long mate has equal specified endpoint colors; extra case needed");
      // Unit shorts consumed; the two long sides must pair. Since a != b,
      // their other endpoints have colors b and a, respectively.
      const t=rows.concat([[ep("fC",C),ep("otherC",b)],[ep("fX",x),ep("otherX",a)]]).filter(isC);
      stats.F2_unit_shorts++;assert(!pairable(t),"F2 unit shorts surviving pairing");
    }
  }
  return {N,bound,heights,sum,areaNumerator:4*sum,areaDenominator:N*N,octagonColorChecks:stats};
}
console.log(JSON.stringify(verify(),null,2));
