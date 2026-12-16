#!/usr/bin/env node
// Exact fixed-arithmetic shape prefilter. Usage: node fixed_shape_prefilter.js min max [budget] [vertex]
// It reuses the continuum interval contractor and CDF tests without changing their arithmetic.
'use strict';
const fs=require("node:fs");
const path=require("node:path");
const vm=require("node:vm");
const context=vm.createContext({console});
const source=fs.readFileSync(path.join(__dirname,"..","round-27","verify_small_d.js"),"utf8");
vm.runInContext(source+"\nthis.api={B1,test,Q};",context);
const {B1,test,Q}=context.api, IQ=BigInt(Q), Q2=IQ*IQ, Q4=Q2*Q2;
const ff=Math.floor, cc=Math.ceil;
function seedFloor(seed,pred){
 let i=ff(seed);while(i>0&&!pred(BigInt(i)))--i;
 while(pred(BigInt(i+1)))++i;
 return i;
}
function shape(j,y,k){
 const n=j*j+3*y*y,N=BigInt(n),K=BigInt(k);
 const NH=BigInt(3*y*y)*Q2, K4=K*K*K*K, ptest=12n*Q4*K4;
 const h=seedFloor(Q*Math.sqrt((3*y*y)/n),a=>a*a*N<=NH);
 const Qk=2*Math.sqrt(3)*k*k/n;
 const small=48n*K4<N*N;
 const s=seedFloor(Q*Math.sqrt(small?Qk:1-Qk),a=>{
  if(small)return a*a*a*a*N*N<=ptest;
  let b=Q2-a*a;return b>=0n&&b*b*N*N>=ptest;
 });
 const d=seedFloor(3*Q/Math.sqrt(n),a=>a*a*N<=9n*Q2);
 const D=BigInt(d)*BigInt(d)*N===9n*Q2?d:d+1;
 return {b:[h,y?h+1:h,s,s+1,-cc(D/2),cc(23*Q/20),0,D,0],D};
}
function verify(j,y,k,budget){
 const {b,D}=shape(j,y,k),stack=[b];
 let boxes=0,reject=0,ctr=0,floor=0;
 while(stack.length&&boxes<budget){
  const w=stack.pop();boxes++;
  const B=B1(w,D);
  if(!B){reject++;ctr++;continue;}
  w[4]=B.c[0];w[5]=B.c[1];
  const [ok,hint]=test(B,D,w[8]);
  if(ok){reject++;continue;}
  const j=(w[5]-w[4])*1.7>=(w[7]-w[6])*1.3?4:6;
  const mid=ff((w[j]+w[j+1])/2);
  if(mid<=w[j]||mid>=w[j+1]){floor++;break;}
  const a=w.slice(),b=w.slice();a[j+1]=mid;b[j]=mid;a[8]=b[8]=hint;
  stack.push(b,a);
 }
 return {good:stack.length===0&&floor===0,boxes,reject,ctr,floor,remain:stack.length};
}
const lo=Number(process.argv[2]),hi=Number(process.argv[3]);
const budget=Number(process.argv[4]||3500),vertex=process.argv[5]==="vertex";
if(!(Number.isInteger(lo)&&Number.isInteger(hi)&&lo<=hi&&lo>0&&budget>0&&hi<=1000000))process.exit(2);
let rows=0,cases=0,eliminated=0,nodes=0,fail=0;
for(let j=1;j<=Math.sqrt(vertex?hi*hi:hi);j++){
 if(vertex&&(j<lo||j>hi||j%2))continue;
 for(let y=vertex?0:(j%2||2);vertex?y===0:3*y<j;y+=2){
  const D=j*j+3*y*y;
  if(vertex?!(j>=lo&&j<=hi):(D<lo||D>hi))continue;
  if(D<=9)throw Error("the shoulder argument assumes d<1");
  const survivors=[];
  for(let k=1;12*k**4<D*D;k++){
   cases++;const r=verify(j,y,k,budget);
   nodes+=r.boxes;if(r.good)eliminated++;
   else{fail++;survivors.push([k,r.boxes,r.floor,r.remain]);}
  }
  rows++;
  console.log(JSON.stringify({j,y,D,survivors}));
 }
}
console.log(JSON.stringify({lo,hi,vertex,budget,rows,cases,eliminated,nodes,fail}));
