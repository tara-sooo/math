#!/usr/bin/env node
// Emit final unconditional theorem after all 72 order modules are built.
import fs from "node:fs";
const names=["cert1Extended","cert2","cert3"];
let out=names.flatMap(c=>Array.from({length:24},(_,i)=>"import RandomPascal.Generated."+c+".O"+i));
out.push("open Filter Topology","noncomputable section","namespace RandomPascal","set_option maxHeartbeats 0","set_option maxRecDepth 100000");
for(const c of names){
  const root="RandomPascal.Generated."+c+".O";
  // Every permutation is among these 24 entries; prove by finite enumeration.
  out.push("theorem orders_"+c+" (o : Equiv.Perm (Fin 4)) :\n    "+Array.from({length:24},(_,i)=>"o = "+root+i+".order").join(" ∨\n    ")+" := by\n  fin_cases o <;> decide +kernel");
  out.push("theorem bounds_"+c+" (o : Equiv.Perm (Fin 4)) (x : R4)\n    (hx : x ∈ generatedCone (orderVertices o)) (k : Fin 4) :\n    0 ≤ (bernsteinForm "+c+" (orderBranch o) k).eval x := by\n  rcases orders_"+c+" o with "+Array(24).fill("rfl").join(" | ")+"\n"+Array.from({length:24},(_,i)=>"  · exact "+root+i+".accepted x hx k").join("\n"));
}
out.push(
"theorem local_extended_cone (p : ℝ) (hl : 19964/100000 ≤ p) (hu : p ≤ 203/1000) : LocalCertificate cert1Extended p := by\n  apply localCertificate_of_orderBounds cert1Extended bounds_cert1Extended (by decide) (by norm_num [lowP,highP,cert1Extended,cert1]) p\n  · exact hl\n  · change p ≤ (20300 : ℝ)/100000\n    linarith",
"theorem local_second_cone (p : ℝ) (hl : 203/1000 ≤ p) (hu : p ≤ 206/1000) : LocalCertificate cert2 p :=\n  localCertificate_of_orderBounds cert2 bounds_cert2 (by decide) (by norm_num [lowP,highP,cert2]) p hl hu",
"theorem local_third_cone (p : ℝ) (hl : 206/1000 ≤ p) (hu : p ≤ 1) : LocalCertificate cert3 p := by\n  apply localCertificate_of_orderBounds cert3 bounds_cert3 (by decide) (by norm_num [lowP,highP,cert3]) p\n  · change (103 : ℝ)/500 ≤ p\n    linarith\n  · change p ≤ (500 : ℝ)/500\n    linarith",
"theorem mean_diverges_ge_19964 (p : ℝ) (hp : 19964/100000 ≤ p) (hp' : p ≤ 1) :\n    Tendsto (RandPascal.meanN p) atTop atTop :=\n  mean_diverges_extended local_extended_cone local_second_cone local_third_cone p hp hp'",
"theorem mean_diverges_ge_one_fifth (p : ℝ) (hp : 1/5 ≤ p) (hp' : p ≤ 1) :\n    Tendsto (RandPascal.meanN p) atTop atTop :=\n  mean_diverges_ge_19964 p (by linarith) hp'",
"#print axioms mean_diverges_ge_19964","#print axioms mean_diverges_ge_one_fifth","end RandomPascal");
fs.writeFileSync("RandomPascal/Generated/Conclusion.lean",out.join("\n")+"\n");
