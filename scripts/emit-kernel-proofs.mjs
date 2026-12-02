#!/usr/bin/env node
// Generate actual kernel proofs from a complete subdivision artifact.
// Usage: node scripts/emit-kernel-proofs.mjs cert1Extended.cones.json [group 0..3]
// Every closed arithmetic computation uses decide +kernel. All emitted
// literal intermediate forms and vertices are checked for exact equality.
import fs from "node:fs";
import { parseCertificates, generateModel } from "./generate-cones.mjs";
const S=12884901888n;
const add=(u,v)=>u.map((a,i)=>a+v[i]);
const scale=(u,c)=>u.map(x=>x*c);
const dot=(u,v)=>u.reduce((a,x,i)=>a+x*v[i],0n);
const gcd=(a,b)=>b?gcd(b,a%b):a;
const abs=x=>x<0n?-x:x;
const bit=(n,j)=>(n>>j)&1;
const V=v=>"⟨"+v.join(", ")+"⟩";
const F=f=>"⟨"+V(f.linear)+", ["+f.atoms.map(t=>"⟨"+V(t.normal)+", "+t.coeff+"⟩").join(",\n  ")+"]⟩";
const vertices=v=>"!["+v.map(V).join(", ")+"]";

function canonical(v){
  const g=v.reduce((a,x)=>gcd(a,abs(x)),0n);
  return g?[v.map(x=>x/g*(v.find(x=>x!==0n)<0n?-1n:1n)),g]:[v,0n];
}
function model(c,b,k){
  const m=generateModel(c,b),s=(k===0||k===3?1n:3n)*c.den**3n;
  const atoms=new Map();
  function put(v,coeff){
    const [normal,g]=canonical(v.map(BigInt)),key=normal.join(",");
    if(!atoms.has(key))atoms.set(key,{normal,coeff:0n});
    atoms.get(key).coeff+=g*coeff;
  }
  // This order is exactly rawBernsteinForm followed by aggregateAtoms.
  for(let side=0;side<2;side++)for(const [u,v,f] of c.terms)
    for(const n of [u,v])put(side?[0,...n]:[...n,0],-3n*f*s);
  for(let side=0;side<2;side++)for(const [u,v,f,h] of c.terms){
    put(side?[0,...u]:[...u,0],(side?-12n:12n)*h*s);
    put(side?[0,...v]:[...v,0],(side?12n:-12n)*h*s);
  }
  function weight(z){
    let w=0n;
    for(let mask=0;mask<8;mask++){
      if(bit(mask,0)+bit(mask,1)+bit(mask,2)!==k)continue;
      let q=1n;
      for(let j=0;j<3;j++){
        const p=bit(mask,j)?c.hi:c.lo;
        q*=bit(z,j)?p:c.den-p;
      }
      w+=q;
    }
    return w;
  }
  for(let z=0;z<8;z++)for(const [u,v,f] of c.terms)for(const n of [u,v]){
    const a=[0,0,0,0];
    for(let j=0;j<3;j++){
      const l=bit(z,j)?1:(bit(b,j)?1:-1),r=bit(z,j)?1:-l;
      a[j]+=n[j]*l;a[j+1]+=n[j]*r;
    }
    put(a,6n*f*weight(z));
  }
  const expected=new Map(m.ts.map(t=>[t.v.join(","),t.w[k]]));
  for(const [key,t] of atoms)if(t.coeff!==(expected.get(key)||0n))
    throw Error("coefficient mismatch: "+key);
  for(const [key,w] of expected)if(w!==(atoms.get(key)?.coeff||0n))
    throw Error("missing coefficient: "+key);
  return {linear:m.linear[k],atoms:[...atoms.values()]};
}
function compress(f,v){
  let linear=f.linear.slice(),atoms=[];
  for(const t of f.atoms){
    const ds=v.map(x=>dot(t.normal,x));
    if(ds.every(d=>d>=0n))linear=add(linear,scale(t.normal,t.coeff));
    else if(ds.every(d=>d<=0n))linear=add(linear,scale(t.normal,-t.coeff));
    else atoms.push(t);
  }
  return {linear,atoms};
}
function rootV(p){
  return Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>
    p.indexOf(j)<=i?S/BigInt(i+1):0n));
}
function parseTree(codes){
  let cursor=0;
  function read(){
    if(cursor>=codes.length)throw Error("incomplete tree");
    const code=codes[cursor++];
    if(code===-1)return {leaves:1};
    const i=Math.floor(code/4),j=code%4;
    if(i<0||j<0||i>=4||j>=4||i===j)throw Error("invalid split");
    const l=read(),r=read();return {i,j,l,r,leaves:l.leaves+r.leaves};
  }
  const t=read();if(cursor!==codes.length)throw Error("trailing tree data");return t;
}
function children(t,v){
  const sum=add(v[t.i],v[t.j]);
  if(sum.some(x=>x%2n!==0n))throw Error("noninteger midpoint");
  const mid=sum.map(x=>x/2n),vl=v.slice(),vr=v.slice();vl[t.j]=mid;vr[t.i]=mid;
  return [vl,vr];
}
function treeTerm(t){
  return t.leaves===1?".leaf":".split "+t.i+" "+t.j+" ("+treeTerm(t.l)+") ("+treeTerm(t.r)+")";
}
const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const group=process.argv[3]===undefined?-1:Number(process.argv[3]);
const c=parseCertificates(fs.readFileSync("RandomPascal/Certificate.lean","utf8")).find(c=>c.name===input.stats.name);
if(!c||input.stats.completedRoots!==24||input.stats.frontier!==0||input.roots.length!==24||input.unfinished)
  throw Error("complete certificate required");
const folder="RandomPascal/Generated/"+c.name;
fs.mkdirSync(folder,{recursive:true});
let chunks=0,joins=0,totalLeaves=0;
for(let n=0;n<24;n++){
  if(group>=0&&Math.floor(n/6)!==group)continue;
  const root=input.roots[n],p=root.order,b=root.b,t=parseTree(root.tree);
  const inv=[0,1,2,3].map(j=>p.indexOf(j));
  if(new Set(p).size!==4||p.length!==4||inv.some(i=>i<0)||b!==[0,1,2].reduce((s,j)=>s+(inv[j]<inv[j+1]?1<<j:0),0))throw Error("bad order");
  totalLeaves+=t.leaves;
  const ns="RandomPascal.Generated."+c.name+".O"+n;
  const v0=rootV(p);
  const shared=[
    "import RandomPascal.ConeChunks",
    "namespace "+ns,
    "open RandomPascal",
    "set_option maxHeartbeats 0",
    "set_option maxRecDepth 100000",
    "def order : Equiv.Perm (Fin 4) := ⟨!["+p.join(",")+"], !["+inv.join(",")+"], by intro i; fin_cases i <;> decide, by intro i; fin_cases i <;> decide⟩",
    "def verts : IntVertices := "+vertices(v0),
    "theorem verts_eq : rootIntVertices order = verts := by\n  funext i; fin_cases i <;> decide +kernel",
    "theorem branch_eq : orderBranch order = "+b+" := by decide +kernel",
    "end "+ns
  ];
  fs.writeFileSync(folder+"/O"+n+"Base.lean",shared.join("\n")+"\n");
  for(let k=0;k<4;k++){
    const K=ns+".K"+k, lines=[
      "import RandomPascal.Generated."+c.name+".O"+n+"Base",
      "namespace "+K,
      "open RandomPascal",
      "set_option maxHeartbeats 0",
      "set_option maxRecDepth 100000"
    ];
    let id=0;
    const emit=s=>lines.push(s);
    const f0=model(c,b,k);
    emit("def rootForm : ConeForm := "+F(f0));
    emit("theorem rootForm_eq : bernsteinForm "+c.name+" (orderBranch order) "+k+" = rootForm := by\n  rw [branch_eq]\n  decide +kernel");
    function prove(t,f,v,fn,vn){
      const a="n"+id++;
      // Cut by leaf count and arithmetic size, not by arbitrary tree depth.
      // Fixed-sign removal makes most deep blocks contain few atoms.
      const work=t.leaves*Math.max(1,f.atoms.length);
      if(t.leaves===1||(t.leaves<=64&&work<=512)){
        chunks++;
        emit("def "+a+"T : ConeTree := "+treeTerm(t));
        emit("theorem "+a+"H : checkReducedTree "+fn+" "+vn+" "+a+"T = true := by decide +kernel");
        return a;
      }
      joins++;
      const g=compress(f,v),[vl,vr]=children(t,v);
      const gn=a+"F",ln=a+"L",rn=a+"R";
      emit("def "+gn+" : ConeForm := "+F(g));
      emit("theorem "+gn+"E : compressForm "+fn+" "+vn+" = "+gn+" := by decide +kernel");
      emit("def "+ln+" : IntVertices := "+vertices(vl));
      emit("def "+rn+" : IntVertices := "+vertices(vr));
      emit("theorem "+ln+"E : intChild "+vn+" "+t.i+" "+t.j+" = "+ln+" := by\n  funext q; fin_cases q <;> decide +kernel");
      emit("theorem "+rn+"E : intChild "+vn+" "+t.j+" "+t.i+" = "+rn+" := by\n  funext q; fin_cases q <;> decide +kernel");
      const l=prove(t.l,g,vl,gn,ln),r=prove(t.r,g,vr,gn,rn);
      emit("def "+a+"T : ConeTree := .split "+t.i+" "+t.j+" "+l+"T "+r+"T");
      emit("theorem "+a+"H : checkReducedTree "+fn+" "+vn+" "+a+"T = true :=\n  checkReducedTree_join "+fn+" "+gn+" "+vn+" "+ln+" "+rn+" "+t.i+" "+t.j+" "+l+"T "+r+"T (by decide) (by decide +kernel) "+gn+"E "+ln+"E "+rn+"E "+l+"H "+r+"H");
      return a;
    }
    const a=prove(t,f0,v0,"rootForm","verts");
    emit("theorem accepted (x : R4) (hx : x ∈ generatedCone (orderVertices order)) :\n    0 ≤ (bernsteinForm "+c.name+" (orderBranch order) "+k+").eval x :=\n  orderBound_of_chunk "+c.name+" order "+k+" rootForm verts "+a+"T rootForm_eq verts_eq "+a+"H x hx");
    emit("#print axioms accepted");
    emit("end "+K);
    fs.writeFileSync(folder+"/O"+n+"K"+k+".lean",lines.join("\n")+"\n");
  }
  const out=[0,1,2,3].map(k=>"import RandomPascal.Generated."+c.name+".O"+n+"K"+k);
  out.push("namespace "+ns,"open RandomPascal",
    "theorem accepted (x : R4) (hx : x ∈ generatedCone (orderVertices order)) (k : Fin 4) :\n    0 ≤ (bernsteinForm "+c.name+" (orderBranch order) k).eval x := by\n  fin_cases k\n  · exact K0.accepted x hx\n  · exact K1.accepted x hx\n  · exact K2.accepted x hx\n  · exact K3.accepted x hx",
    "#print axioms accepted","end "+ns);
  fs.writeFileSync(folder+"/O"+n+".lean",out.join("\n")+"\n");
}
console.log(JSON.stringify({certificate:c.name,group,leaves:totalLeaves,chunks,joins}));
