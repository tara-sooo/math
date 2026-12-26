import audit.Square34.C0_10_5

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_10L1 : strongLayout 3 (table34[0]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,4,7,7] [3,2,5,0,6,5,3] = ⟨3,5,12,#[3,0,2,3,3,1,1,2,0,3,2,1],#[1,2,3,4,0,6,7,8,9,10,11,5],#[1,1,1,2,3,4,4,5,5,5,6,7],#[3,2,19,59,59,9,10,2,3,19,10,9],#[2,3,3,4],#[true,false,false,false],true⟩ := by rfl
theorem c0_10reject1 : joinedTest 3 (table34[0]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,4,7,7] [3,2,5,0,6,5,3] = false := by
  unfold joinedTest
  rw [c0_10L1]
  all_goals decide +kernel
#print axioms c0_10reject1

private theorem c0_10L2 : strongLayout 3 (table34[0]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,4,7,7] [3,2,5,6,0,5,3] = ⟨3,5,12,#[3,0,2,3,3,1,1,2,3,0,2,1],#[1,2,3,4,0,6,7,8,9,10,11,5],#[1,1,1,2,3,4,4,5,5,5,6,7],#[3,2,19,59,59,9,10,19,3,2,10,9],#[2,3,3,4],#[true,false,false,false],true⟩ := by rfl
theorem c0_10reject2 : joinedTest 3 (table34[0]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,4,7,7] [3,2,5,6,0,5,3] = false := by
  unfold joinedTest
  rw [c0_10L2]
  all_goals decide +kernel
#print axioms c0_10reject2

private theorem c0_10keys : c0_10A.all (fun w => c0_10K.contains (signature true w)) = true := by decide +kernel
private theorem c0_10pairs : pairList c0_10A c0_10B = [([7,0,4,7,7],[3,2,3,5,0,6,5]),([7,0,4,7,7],[3,2,5,0,6,5,3]),([7,0,4,7,7],[3,2,5,6,0,5,3])] := by decide +kernel
theorem exclude0_10 : Excludes (table34[0]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c0_10K) (us:=c0_10A) (vs:=c0_10B) (by decide +kernel) (by decide +kernel)
  · exact c0_10ACensus
  · exact c0_10keys
  · exact c0_10BCensus
  · rw [c0_10pairs]
    all_goals simp only [List.any_cons,List.any_nil,c0_10reject0,c0_10reject1,c0_10reject2,Bool.false_or]
#print axioms exclude0_10

end CurvedJ3.AuditSheets34
