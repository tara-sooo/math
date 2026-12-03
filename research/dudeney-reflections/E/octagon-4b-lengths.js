function main(){
const pair=(a,b)=>`${Math.min(a,b)},${Math.max(a,b)}`;
const perms=a=>a.length===0?[[]]:a.flatMap((x,i)=>a.indexOf(x)===i?perms(a.slice(0,i).concat(a.slice(i+1))).map(r=>[x,...r]):[]);
const words=perms([0,0,1,1,2,2,3,3]).filter(c=>c.join("")===Array.from({length:8},(_,i)=>c.slice(i).concat(c.slice(0,i)).join("")).sort()[0]);
const sourceWords=words.map(c=>{const m={};for(let i=0;i<8;i++){let k=pair(c[i],c[(i+1)%8]);m[k]=(m[k]||0)+1}return {c,m}});
function sourceSupply(cols,mate){
const used={};for(let i=0;i<cols.length;i++)if(mate[i]===-1){let k=cols[i];used[k]=(used[k]||0)+1}
return sourceWords.filter(({m})=>[...new Set([...Object.keys(m),...Object.keys(used)])].every(k=>(m[k]||0)>=(used[k]||0)&&((m[k]||0)-(used[k]||0))%2===0)).map(({c})=>c.join(""));
}
function* matchings(cols,m=Array(cols.length).fill(-2)){
const i=m.indexOf(-2);if(i<0){yield m.slice();return}
m[i]=-1;yield*matchings(cols,m);m[i]=-2;
for(let j=i+1;j<m.length;j++)if(m[j]===-2&&cols[j]===cols[i]){m[i]=j;m[j]=i;yield*matchings(cols,m);m[i]=m[j]=-2}
}
function analyze(m){
const visited=new Set(),components=[];
for(let k=0;k<m.length;k++)if(!visited.has(k)){
let a=Array(m.length).fill(null);a[k]=[1,0];let todo=[k],fixed=null,bad=false,src=0;
function fix(val){if(fixed&&(val[0]!==fixed[0]||val[1]!==fixed[1]))bad=true;else fixed=val}
for(let h=0;h<todo.length;h++){
let i=todo[h];visited.add(i);let [s,c]=a[i];
if(m[i]===-1){src++;fix([2*s,-2*c*s])}
for(const [j,sg,add] of [[i^1,-1,1],...(m[i]>=0?[[m[i],1,0]]:[])]){
let p=[s*sg,c*sg+add];
if(a[j]===null){a[j]=p;todo.push(j)}
else if(p[0]===a[j][0]){if(p[1]!==a[j][1])bad=true}
else {const q=2*(a[j][1]-p[1])/(p[0]-a[j][0]);if(!Number.isInteger(q))throw Error("half integer");fix([0,q])}
}
}
if(bad)return null;
// 2*t = p*b+q. Each length is s*t+c, positivity follows from [b,1-b], 1/2 or a free t in (0,1).
let ls=todo.map(i=>{let [s,c]=a[i];return {i,expr:fixed?[s*fixed[0],s*fixed[1]+2*c]:[s,c]}});
if(fixed&&ls.some(({expr:[p,q]})=>!((p===2&&q===0)||(p===-2&&q===2)||(p===0&&q===1))))return null;
if(!fixed&&ls.some(({expr:[s,c]})=>!((s===1&&c===0)||(s===-1&&c===1))))throw Error("unexpected free coefficient");
components.push({terminals:todo,kind:src?"source_path":fixed?"half_cycle":"free_cycle",sourceEndpoints:src,ls});
}
return components
}
let one=[],mc=0,lp=0,layouts=0;
for(let f=0;f<4;f++)for(let w=0;w<4;w++)for(const roots of perms([0,1,2,3].filter(i=>i!==f))){
let rows=[0,1,2,3].filter(i=>i!==w).map((i,j)=>[pair(i,roots[j]),pair(roots[j],(i+1)%4)]);
rows.push([pair(f,w),pair(f,(w+1)%4)]);
let cols=rows.flat();layouts++;
for(const mate of matchings(cols)){mc++;let comps=analyze(mate);if(!comps)continue;lp++;let supply=sourceSupply(cols,mate);if(!supply.length)continue;one.push({f,w,roots,cols,mate,components:comps,sourceWords:supply});}
}
let hist={};for(const x of one){let k=x.components.map(c=>`${c.kind}:${c.terminals.length/2}`).sort().join("+");hist[k]=(hist[k]||0)+1}
let overlap=[];
for(const c of [[1,2,0,3],[1,2,3,0]])for(const roots of [[2,3],[3,2]]){
let cols=[pair(c[1],roots[0]),pair(roots[0],c[2]),pair(c[3],roots[1]),pair(roots[1],c[0]),"0,2","1,3"];
let tested=0,consistent=0,pass=[];
for(const mate of matchings(cols)){
tested++;
// Exact linear equations in length variables, RHS p*b+q. b irrational.
const eq=[[1,1,0,0,0,0,0,1],[0,0,1,1,0,0,0,1],[0,0,0,0,1,-1,0,0]].map(r=>r.map(BigInt));
for(let i=0;i<6;i++)if(mate[i]<i){let r=Array(8).fill(0n);r[i]=1n;if(mate[i]<0)r[6]=1n;else r[mate[i]]=-1n;eq.push(r)}
let p=0;for(let j=0;j<6;j++){let i=eq.findIndex((r,k)=>k>=p&&r[j]!==0n);if(i<0)continue;[eq[i],eq[p]]=[eq[p],eq[i]];let a=eq[p][j];for(let k=0;k<eq.length;k++)if(k!==p&&eq[k][j]){let b=eq[k][j];eq[k]=eq[k].map((v,l)=>a*v-b*eq[p][l])}p++}
if(eq.some(r=>r.slice(0,6).every(v=>v===0n)&&(r[6]!==0n||r[7]!==0n)))continue;
consistent++;
let supply=sourceSupply(cols,mate);if(!supply.length)continue;
pass.push({mate,sourceWords:supply,reduced:eq.filter(r=>r.some(v=>v!==0n)).map(r=>r.map(String))});
}
overlap.push({corners:c,roots,cols,tested,consistent,pass});
}
return {oneFlat:{layouts,matchings:mc,lengthPass:lp,sourceWordCount:words.length,sourcePass:one.length,hist,records:one},overlap};
}
console.log(JSON.stringify(main(),null,2));
