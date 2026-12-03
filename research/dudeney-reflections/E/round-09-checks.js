function check(){
 const assert=(p,m)=>{if(!p)throw Error(m)};
 const par=(a,b)=>[Math.min(a,b),Math.max(a,b)].join(",");
 let graphs=0,connected=0,subdivisions=0,chords=0;
 function even(n,es,mask){let d=Array(n).fill(0);es.forEach(([u,v],i)=>{if(mask>>i&1){d[u]^=1;d[v]^=1}});return d.every(v=>v===0)}
 for(let n=2;n<=4;n++){
   const pairs=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)pairs.push([u,v]);
   for(let k=0;k<3**pairs.length;k++){
     let j=k,es=[];for(const e of pairs){let m=j%3;j=Math.floor(j/3);for(let t=0;t<m;t++)es.push(e)}
     if(es.length>9)continue;
     graphs++;
     const seen=new Set([0]);let changed=true;
     while(changed){changed=false;for(const [u,v] of es){if(seen.has(u)&&!seen.has(v)){seen.add(v);changed=true}if(seen.has(v)&&!seen.has(u)){seen.add(u);changed=true}}}
     if(seen.size!==n)continue;
     connected++;
     const masks=[];for(let b=0;b<2**es.length;b++)if(even(n,es,b))masks.push(b);
     assert(masks.length===2**(es.length+1-n),"rank");
     const [u,v]=es[0],split=[[u,n],...es.slice(1),[n,v]];
     for(let b=0;b<2**split.length;b++){
       let equal=(b&1)===((b>>es.length)&1),old=b&((1<<es.length)-1);
       assert(even(n+1,split,b)===(equal&&even(n,es,old)),"split");subdivisions++;
     }
     const newEdges=[...es,[0,n-1]],cycle=Array.from({length:2**newEdges.length},(_,i)=>i).find(b=>(b>>es.length&1)&&even(n,newEdges,b));
     assert(cycle!==undefined,"chord cycle");
     for(let b=0;b<2**newEdges.length;b++)if(even(n,newEdges,b)){
       const x=b^((b>>es.length&1)?cycle:0);assert(x<2**es.length&&even(n,es,x),"chord");chords++;
     }
   }
 }
 const perms=(arr)=>arr.length===0?[[]]:arr.flatMap((v,i)=>arr.indexOf(v)===i?perms([...arr.slice(0,i),...arr.slice(i+1)]).map(p=>[v,...p]):[]);
 const pp=new Map();
 for(const c of perms([0,0,1,1,2,2,3,3])){
   if(c[0]!==0)continue;
   let counts={};for(let i=0;i<8;i++){let k=par(c[i],c[(i+1)%8]);counts[k]=(counts[k]||0)+1}
   pp.set(JSON.stringify(Object.entries(counts).sort()),{counts,c});
 }
 let layouts=0,matches=0,feasible=0,sourceFeas=0,layoutPass=0;
 for(let f=0;f<4;f++)for(let w=0;w<4;w++){
   let sides=[0,1,2,3].filter(i=>i!==w);
   for(let roots of perms([0,1,2,3].filter(i=>i!==f))){
     let rows=sides.map((i,j)=>[par(i,roots[j]),par(roots[j],(i+1)%4)]);
     rows.push([par(f,w),par(f,(w+1)%4)]);
     const col=rows.flat();layouts++;
     const mate=Array(8).fill(-2);let found=false;
     function rec(){
       const i=mate.indexOf(-2);
       if(i===-1){
         matches++;
         // lengths 1 and a-1 alternate, with a>2; cycles choose a/2.
         const vals=Array(8).fill(null),q=[];
         for(let j=0;j<8;j++)if(mate[j]===-1){vals[j]=0;q.push(j)}
         for(let h=0;h<q.length;h++){
           let j=q[h],k=j^1,want=1-vals[j];
           if(vals[k]!==null&&vals[k]!==want)return;
           if(vals[k]===null){vals[k]=want;q.push(k)}
           let l=mate[j];if(l>=0){if(vals[l]!==null&&vals[l]!==vals[j])return;if(vals[l]===null){vals[l]=vals[j];q.push(l)}}
         }
         feasible++;
         let needs={};for(let j=0;j<8;j++)if(mate[j]===-1)needs[col[j]]=(needs[col[j]]||0)+1;
         for(let {counts} of pp.values()){
           let keys=new Set([...Object.keys(counts),...Object.keys(needs)]);
           if([...keys].every(k=>(counts[k]||0)>=(needs[k]||0)&&((counts[k]||0)-(needs[k]||0))%2===0)){sourceFeas++;found=true;break}
         }
         return;
       }
       mate[i]=-1;rec();mate[i]=-2;
       for(let j=i+1;j<8;j++)if(mate[j]===-2&&col[i]===col[j]){
         mate[i]=j;mate[j]=i;rec();mate[i]=mate[j]=-2;
       }
     }
     rec();if(found)layoutPass++;
   }
 }
 return {graphs,connected,subdivisionMasks:subdivisions,chordEvenMasks:chords,octagon4BOneFlat:{layouts,matches,lengthPass:feasible,sourceColorPass:sourceFeas,layoutPass,sourceColorMultisets:pp.size}}
}
console.log(JSON.stringify(check(),null,2));
