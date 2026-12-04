import {buildModels,runCertificates} from "./generate-r2.mjs";

function masksFor(r,y){
  let bad=0n,pos=0n;
  for(let i=0;i<2*r;i++)for(let j=i;j<2*r;j++){
    const v=(i%2?1:-1)*y[i>>1]+(j%2?1:-1)*y[j>>1];
    const bit=1n<<BigInt(i*2*r+j);
    if(v<0)bad|=bit;
    if(v>0)pos|=bit;
  }
  const u=y.slice(0,3).reduce((a,b)=>a+b,0),v=y.slice(3,7).reduce((a,b)=>a+b,0);
  return {bad,pos,neg:3*u+2*v<0||2*u+v<0,y};
}

export function makeHints(models,tables){
  const global=new Map();
  for(let i=0;i<models.length;i++){
    const r=models[i].r;
    if(!global.has(r))global.set(r,new Map());
    for(const [k,y] of tables[i])global.get(r).set(k,y);
  }
  let out="import CurvedDudeney.RawFinite\n\nnamespace CurvedDudeney.Epsilon\n";
  const summary=[];
  for(const [r,t] of global){
    const freq=new Map();
    for(const y of t.values()){
      const k=y.join(",");
      freq.set(k,(freq.get(k)||0)+1);
    }
    const candidates=[...freq].sort((a,b)=>b[1]-a[1]).map(([k])=>masksFor(r,k.split(",").map(Number)));
    let rem=[...t.keys()],chosen=[];
    while(rem.length){
      let best=null,bestN=0;
      for(const m of candidates){
        let n=0;
        for(const k of rem)if(!(k&m.bad)&&(m.neg||!!(k&m.pos)))n++;
        if(n>bestN){best=m;bestN=n;}
      }
      if(!best)throw Error("uncovered support");
      chosen.push(best);
      rem=rem.filter(k=>(k&best.bad)||(!best.neg&&!(k&best.pos)));
    }
    const lines=chosen.map(m=>`(${m.bad},${m.pos},${m.neg?"true":"false"},[${m.y.join(",")}])`);
    const names=[];
    for(let i=0;i<lines.length;i+=12){
      const name=`r2Hints${r}_${i/12}`;
      names.push(name);
      out+=`\ndef ${name} : List (ℕ × ℕ × Bool × List ℤ) := [\n  ${lines.slice(i,i+12).join(",\n  ")}\n]\n`;
    }
    out+=`\ndef r2Hints${r} : List (ℕ × ℕ × Bool × List ℤ) := ${names.join(" ++ ")}\n`;
    summary.push({rows:r,supports:t.size,hints:chosen.length});
  }
  out+="\nend CurvedDudeney.Epsilon\n";
  return {out,summary};
}

const {models,profiles}=buildModels();
const {stats,tables,distinct}=runCertificates(models);
const {out,summary}=makeHints(models,tables);
console.error(JSON.stringify({profiles,stats,distinct,summary}));
process.stdout.write(out);
