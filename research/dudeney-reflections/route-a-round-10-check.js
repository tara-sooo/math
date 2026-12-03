// Round 10 A48/A49: exact finite necessary source layouts; no physical shape enumeration.
// Run with node. All calculations are small integers, exact.
function verify(){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const sigmas=[[1,0,3,2],[2,3,0,1],[3,2,1,0]];
 function* words(counts=[2,2,2,2],p=[]){
  if(p.length===8){yield p;return}
  for(let i=0;i<4;i++)if(counts[i]){counts[i]--;yield* words(counts,[...p,i]);counts[i]++}
 }
 const pair=(a,b)=>[Math.min(a,b),Math.max(a,b)].join('');
 const bag=a=>a.slice().sort().join(',');
 const e=(s,i)=>pair(s[i],s[(i+1)%8]);
 const all=[...words()];
 assert(all.length===2520,"source word count");
 const summaries=[],canonical=[];
 for(let si=0;si<3;si++){
  const sigma=sigmas[si],low=[0,1,2,3].map(i=>pair(i,sigma[(i+1)%4]));
  const stats={},qCount=[0,0,0,0],qSets=new Set(),keys=new Set();
  let count=0,rootWitnesses=0;
  for(const s of all)for(let pp=0;pp<2;pp++){
   const is=[0,1,2,3].map(k=>2*k+pp),js=[0,1,2,3].map(k=>2*k+1-pp);
   if(bag(js.map(i=>e(s,i)))!==bag(low))continue;
   const mp=new Map();
   for(const i of is){let p=e(s,i);if(p[0]===p[1])continue;if(!mp.has(p))mp.set(p,[]);mp.get(p).push(i)}
   if(mp.size!==2||[...mp.values()].some(v=>v.length!==2))continue;
   const ppairs=[...mp.values()].map(([i,j])=>[i,j,s[i]===s[j]?-1:1]);
   const qs=[];
   for(let q=0;q<4;q++){
    let cs=[0,1,2,3].filter(c=>c!==q),ps=cs.map(c=>s.flatMap((v,i)=>v===c?[i]:[]));
    let n=0;
    for(const a of ps[0])for(const b of ps[1])for(const c of ps[2]){
     let r=[a,b,c].sort((a,b)=>a-b);
     if(bag([r[1]-r[0],r[2]-r[1],8+r[0]-r[2]])==="2,3,3")n++;
    }
    if(n){qs.push(q);qCount[q]++;rootWitnesses+=n;}
   }
   if(!qs.length)continue;
   count++;qSets.add(qs.join(','));
   const desc=ppairs.map(([i,j,d])=>`${d===1?"P":"R"}${Math.min(j-i,8-j+i)}`).sort().join(',');
   const axes=ppairs.filter(p=>p[2]===-1).map(([i,j])=>(i+j+4)%8);
   const type=desc+(axes.length===2?(axes[0]===axes[1]?":same-axis":":different-axis"):"");
   stats[type]=(stats[type]||0)+1;
   let key=s.join('')+':'+pp;
   for(let j=1;j<8;j++){const t=s.slice(j).concat(s.slice(0,j)).join('')+':'+((pp-j+8)%2);if(t<key)key=t;}
   keys.add(key);
   if(si===0){assert(type==="P2,P2"&&qs.join(',')==="1,3","sigma0 assertion")}
   if(si===2){assert(type==="P2,P2"&&qs.join(',')==="0,2","sigma2 assertion")}
   if(si===1){assert(type==="R2,R2:same-axis"||type==="P4,R4","sigma1 assertion")}
  }
  assert(count===[16,64,16][si],"layout count");
  summaries.push({sigma,low,count,rootWitnesses,types:stats,qCount,qSets:[...qSets].sort(),rotationClasses:keys.size});
  canonical.push([...keys].sort());
 }
 // Rational inequalities used in the overlap and unit arm obstructions.
 assert(3*3>2*2*2,"sqrt(2)<3/2");
 assert(323*323>2*225*225,"sqrt(2)<323/225, hence b<7/15");
 assert(7*7<2*5*5,"sqrt(2)>7/5");
 assert(64+168>225,"(8/15)^2+(7/5)(8/15)>1");
 // Diameter/chord restriction: sqrt2*cos(pi/8)^2=(sqrt2+1)/2>1.
 // Exact certificate for the angle grid's final area lower bound.
 assert(13*314>2*20*100,"(13/20)*3.14>2");
 return {words:all.length,summaries,canonical};
}
console.log(JSON.stringify(verify(),null,2));
