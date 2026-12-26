"use strict";
/* Generate transparent Lean kernel certificates from the existing independent
   cap classifier. Its output consists of candidate lists, never new axioms.
   The orelim grounds every finite input in the checker used by real traces.
   Invocation: node make-sheets.js PATH/TO/PROJECT FRESH-OUTPUT [34|36]
   For 36 the source-four theorem removes every shape except index 1, cases
   3 and 5. For 34 all surviving stage occupancies can be requested. */
const fs=require("fs"),path=require("path"),vm=require("vm");
const [project,out,K0="36"]=process.argv.slice(2);
if(!project||!out||!["34","36"].includes(K0))throw new Error("need project, out and 34 or 36");
const raw=fs.readFileSync(path.join(project,"audit","gap-canonical.js"),"utf8");
const table=vm.runInNewContext(raw+";({stage,allocations,shapeTable34,shapeTable36})");
const tab=K0==="36"?table.shapeTable36:table.shapeTable34;
const root=path.join(out,"audit","Sheets"+K0);fs.mkdirSync(root,{recursive:true});
const ar=x=>"["+x.map(q=>Array.isArray(q)?ar(q):String(q)).join(",")+"]";
const occ=y=>"["+y.map(x=>"⟨"+x.join(",")+"⟩").join(",")+"]";
const head="namespace CurvedJ3.AuditSheets"+K0+"\nopen CurvedJ3.AuditGap CurvedJ3.AuditPort\nset_option maxRecDepth 65536\nset_option maxHeartbeats 3000000\n";
const end="end CurvedJ3.AuditSheets"+K0+"\n";
function put(name,imports,s){fs.writeFileSync(path.join(root,name+".lean"),imports.map(i=>"import "+i).join("\n")+"\n\n"+head+s+"\n"+end);}
const moduleId=n=>"audit.Sheets"+K0+"."+n;
function pods(q,d){const res=[];function go(p,r){if(p.length===d+1){res.push([p,r]);return;}for(let i=0;i<r.length;i++)if(r[i]&&(p.length||i%2)){const n=r.slice();n[i]--;go(p.concat(i),n);}}go([],q);return res;}
function lay(sh,ys,a,b){const s=a.concat(b),l=a.length,k=s.length,suc=s.map((_,i)=>i+1===l?0:i+1===k?l:i+1),co=s.map(x=>x>>1);
 let n=0;const rows=s.map(x=>n+=x%2),keys=s.map((x,i)=>(i<l&&x%2&&s[suc[i]]%2?32:0)+Math.min(co[i],co[suc[i]])*8+Math.max(co[i],co[suc[i]]));
 return "⟨3,"+l+","+k+","+[co,suc,rows,keys,sh.map(x=>x[0]+x[1]+x[2]),sh.map(x=>!!x[3])].map(x=>"#"+ar(x)).join(",")+","+ys.some(x=>x[0]&&x[1]&&x[2])+"⟩";}
const stats=[],cells=[];
function factorial(n){let x=1;for(let k=1;k<=n;k++)x*=k;return x;}
function podRaw(r){return factorial(r.reduce((x,y)=>x+y,0))/r.reduce((x,y)=>x*factorial(y),1);}
function batches(pp,k0){const groups=[];let group=[],sum=0,start=0;
 for(const it of pp){const n=podRaw(it[1]);
  if(group.length&&(group.length>=8||(k0==="34"&&sum+n>58))){groups.push([start,group]);start+=group.length;group=[];sum=0;}
  group.push(it);sum+=n;}
 if(group.length)groups.push([start,group]);return groups;
}
for(let i=0;i<tab.length;i++)for(const [j,ys] of table.allocations(tab[i]).entries()){
 if(K0==="36"&&(i!==1||![3,5].includes(j)))continue;
 let st=table.stage(tab[i],ys);if(!st)continue;
 const {A,B,K,qs,qo,L,ps}=st,id="c"+i+"_"+j,sh="(table"+K0+"["+i+"]!)",yy=occ(ys);
 const dn="D"+i+"_"+j;const defs=ar(qs);
 put(dn,["audit.GapExclude"],"def "+id+"A : List (List Nat) := "+ar(A)+"\ndef "+id+"B : List (List Nat) := "+ar(B)+"\ndef "+id+"K : List Nat := ["+K.join(",")+"]\n");
 const depth={};
 for(const [side,left,q,ws] of [["A",true,qs,A],["B",false,qo,B]]){
   const opt=left===L?"none":"(some "+id+"K)";let d=2,pp=pods(q,d);const len=q.reduce((x,y)=>x+y,0);
   while(K0==="34"&&d<len-1&&pp.some(p=>podRaw(p[1])>35)){pp=pods(q,++d);}
   const fuel=len-1-d;depth[side]=d;
   const pref=id+side, groups=[]; let names=[];
   for(const [pi,[start,rr]] of batches(pp,K0).entries()){const nm=side+i+"_"+j+"_"+pi;let ct="";
    rr.forEach(([p,r],k)=>{let ix=k+start,qid=pref+"p"+ix,val=ws.filter(w=>p.every((v,l)=>v===w[l]));names.push(qid);
     ct+="theorem "+qid+" : readPod "+left+" "+opt+" "+fuel+" ("+ar(p)+","+ar(r)+") = "+ar(val)+" := by decide +kernel\n";});
    put(nm,[moduleId(dn)],ct);groups.push(moduleId(nm));}
   const caption=id+side+"Census", vals=pp.map(([p,r])=>"("+ar(p)+","+ar(r)+")").join(",");
   let ct="private theorem "+pref+"prefixes : capPods "+d+" "+ar(q)+" = ["+vals+"] := by decide +kernel\n";
   const f="(readPod "+left+" "+opt+" "+fuel+")",joiner=pref+"Merge";
   ct+="private theorem "+joiner+" {g : Pod → List (List Nat)} {p : Pod} {ps : List Pod} {w ws : List (List Nat)} (one : g p=w) (rest : ps.flatMap g=ws) : (p::ps).flatMap g=w++ws := by\n  rw [List.flatMap_cons,one,rest]\n";
   const term=names.reduceRight((z,nm)=>"("+joiner+" "+nm+" "+z+")","(rfl : ([] : List Pod).flatMap "+f+" = [])");
   ct+="theorem "+caption+" : census "+left+" "+ar(q)+" "+d+" "+opt+" = "+pref+" := by\n  exact (congrArg (fun v : List Pod => v.flatMap "+f+") "+pref+"prefixes).trans "+term+"\n#print axioms "+caption+"\n";
   put(side+i+"_"+j,groups,ct);
 }
 const allTiles=[];
 ps.forEach(([a,b],k)=>{const nm="T"+i+"_"+j+"_"+k,lid=id+"L"+k,name=id+"reject"+k;
   const params="3 "+sh+" "+yy+" "+ar(a)+" "+ar(b);
   let ct="private theorem "+lid+" : strongLayout "+params+" = "+lay(tab[i],ys,a,b)+" := by rfl\n";
   ct+="theorem "+name+" : joinedTest "+params+" = false := by\n  unfold joinedTest\n  rw ["+lid+"]\n  all_goals decide +kernel\n#print axioms "+name+"\n";
   put(nm,["audit.GapFast"],ct);allTiles.push(moduleId(nm));});
 const S=left=>id+(left?"A":"B"),small=S(L),ks=id+"K";
 const pairs="["+ps.map(([a,b])=>"("+ar(a)+","+ar(b)+")").join(",")+"]";const pks=id+"keys",pr=id+"pairs",exc="exclude"+i+"_"+j;
 let ct="private theorem "+pks+" : "+small+".all (fun w => "+ks+".contains (signature "+L+" w)) = true := by decide +kernel\n";
 ct+="private theorem "+pr+" : pairList "+S(true)+" "+S(false)+" = "+pairs+" := by decide +kernel\n";
 ct+="theorem "+exc+" : Excludes "+sh+" "+yy+" := by\n  apply "+(L?"excluded_left":"excluded_right")+" (d:="+depth[L?"A":"B"]+") (e:="+depth[L?"B":"A"]+") (keys:="+ks+") (us:="+S(true)+") (vs:="+S(false)+") (by decide +kernel) (by decide +kernel)\n";
 ct+="  · exact "+small+"Census\n  · exact "+pks+"\n  · exact "+S(!L)+"Census\n  · rw ["+pr+"]\n";
 ct+=ps.length?"    all_goals simp only [List.any_cons,List.any_nil,"+ps.map((_,k)=>id+"reject"+k).join(",")+",Bool.false_or]\n":"    all_goals rfl\n";
 ct+="#print axioms "+exc+"\n";put("E"+i+"_"+j,[moduleId("A"+i+"_"+j),moduleId("B"+i+"_"+j),...allTiles],ct);
 cells.push([i,j,sh,yy,exc]);stats.push([i,j,st.raw,ps.length]);
}
if(K0==="34"){
 const all=[...cells].sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
 let c="def assigned34 : List (List Shape × List Occupancy) := ["+all.map(z=>"("+z[2]+","+z[3]+")").join(",")+"]\n";
 c+="private def unknown (sh : List Shape) : Bool := (allocations sh).any (fun ys => allowed ys && !assigned34.contains (sh,ys))\n";
 c+="private theorem complete : table34.any unknown=false := by decide +kernel\n";
 c+="private def All (xs : List (List Shape × List Occupancy)) := ∀ z∈xs, Excludes z.1 z.2\n";
 c+="private theorem nil_rows : All [] := by intro z hz; simp at hz\n";
 c+="private theorem cons_row {x : List Shape × List Occupancy} {xs : List (List Shape × List Occupancy)} (one : Excludes x.1 x.2) (tail : All xs) : All (x::xs) := by intro z hz; rcases List.mem_cons.mp hz with rfl|h; exact one; exact tail z h\n";
 c+="private theorem proven : All assigned34 := "+all.reduceRight((k,z)=>"(cons_row (x:=("+z[2]+","+z[3]+")) "+z[4]+" "+k+")","nil_rows")+"\n";
 c+="theorem all_excluded34 {sh : List Shape} {ys : List Occupancy} (hst : sh∈table34) (hs : ys∈allocations sh) : Excludes sh ys := by\n  cases h : allowed ys with\n  | false => exact exclude_banned h\n  | true =>\n    apply proven (sh,ys)\n    by_contra bad\n    have hu : unknown sh=true := List.any_eq_true.mpr ⟨ys,hs,by simp [h,bad]⟩\n    exact Bool.false_ne_true (complete.symm.trans (List.any_eq_true.mpr ⟨sh,hst,hu⟩))\n#print axioms all_excluded34\n";
 put("Complete",all.map(z=>moduleId("E"+z[0]+"_"+z[1])),c);
}
console.log(JSON.stringify(stats));