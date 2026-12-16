// Exact symbolic enumeration of cyclic nonbacktracking three-label returns.
// Usage: node short_universal_return_words.js

function scan(n){
 const counts=new Int16Array(121*121), a=new Int8Array(n);
 let visited=0, id=0, example=null, angular0=0;
 function rec(d,x,y,p,nonzero){
  if(d===n){
    if(a[0]===a[n-1])return;visited++;
    if(x||y)return;
    angular0++;
    if(!nonzero){id++;if(!example)example=Array.from(a);}
    return;
  }
  let s=d%2?-1:1;
  for(let j=(d===0?0:0);j<(d===0?1:3);j++)if(j!==p){
   a[d]=j;
   if(j===0){rec(d+1,x,y,j,nonzero);continue;}
   if(j===1){rec(d+1,x+s,y,j,nonzero);continue;}
   let key=(x+60)*121+y+(s>0?1:0)+60,old=counts[key];counts[key]+=s;
   rec(d+1,x,y+s,j,nonzero+(old===0)-(counts[key]===0));
   counts[key]=old;
  }
 }
 rec(0,0,0,-1,0);
 return {n,visited,angular0,id,example};
}
const out=[];
for(let n=2;n<=22;n+=2)out.push(scan(n));
if(out.slice(0,-1).some(x=>x.id!==0)||out.at(-1).id!==22)throw Error('wrong threshold');
if(typeof text==='function')text(out);else console.log(JSON.stringify(out));
