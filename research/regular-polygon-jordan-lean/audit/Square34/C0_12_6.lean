import audit.Square34.C0_12_5

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_12L1 : strongLayout 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,2,7,7] [3,0,6,3,5,4,5] = ⟨3,5,12,#[3,0,1,3,3,1,0,3,1,2,2,2],#[1,2,3,4,0,6,7,8,9,10,11,5],#[1,1,1,2,3,4,4,4,5,6,6,7],#[3,1,11,59,59,1,3,11,10,18,18,10],#[2,3,3,4],#[true,false,false,false],true⟩ := by rfl
theorem c0_12reject1 : joinedTest 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,2,7,7] [3,0,6,3,5,4,5] = false := by
  unfold joinedTest
  rw [c0_12L1]
  all_goals decide +kernel
#print axioms c0_12reject1

private theorem c0_12L2 : strongLayout 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,2,7,7] [3,0,6,3,5,5,4] = ⟨3,5,12,#[3,0,1,3,3,1,0,3,1,2,2,2],#[1,2,3,4,0,6,7,8,9,10,11,5],#[1,1,1,2,3,4,4,4,5,6,7,7],#[3,1,11,59,59,1,3,11,10,18,18,10],#[2,3,3,4],#[true,false,false,false],true⟩ := by rfl
theorem c0_12reject2 : joinedTest 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,2,7,7] [3,0,6,3,5,5,4] = false := by
  unfold joinedTest
  rw [c0_12L2]
  all_goals decide +kernel
#print axioms c0_12reject2

private theorem c0_12keys : c0_12A.all (fun w => c0_12K.contains (signature true w)) = true := by decide +kernel
private theorem c0_12pairs : pairList c0_12A c0_12B = [([7,0,2,7,7],[3,0,6,3,4,5,5]),([7,0,2,7,7],[3,0,6,3,5,4,5]),([7,0,2,7,7],[3,0,6,3,5,5,4])] := by decide +kernel
theorem exclude0_12 : Excludes (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c0_12K) (us:=c0_12A) (vs:=c0_12B) (by decide +kernel) (by decide +kernel)
  · exact c0_12ACensus
  · exact c0_12keys
  · exact c0_12BCensus
  · rw [c0_12pairs]
    all_goals simp only [List.any_cons,List.any_nil,c0_12reject0,c0_12reject1,c0_12reject2,Bool.false_or]
#print axioms exclude0_12

end CurvedJ3.AuditSheets34
