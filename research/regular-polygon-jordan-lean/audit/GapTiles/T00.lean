import audit.GapFast

/-! Kernel-sized exact reduction tile. Each small literal layout is separately
checked against the transparent geometric-data expression before use. -/
namespace CurvedJ3.AuditGap
open AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000

private theorem layout0_2_0 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,2,0,3,5,6,5] = ⟨3,4,12,#[3,2,3,3,1,0,1,0,1,2,3,2],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,4,4,5,6,6,7],#[19,19,59,59,1,1,1,1,10,19,19,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem reject0_2_0 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,2,0,3,5,6,5] = false := by
  unfold joinedTest
  rw [layout0_2_0]
  decide +kernel

private theorem layout0_2_1 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,2,5,0,5,3,6] = ⟨3,4,12,#[3,2,3,3,1,0,1,2,0,2,1,3],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,4,5,5,6,7,7],#[19,19,59,59,1,1,10,2,2,10,11,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem reject0_2_1 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,2,5,0,5,3,6] = false := by
  unfold joinedTest
  rw [layout0_2_1]
  decide +kernel

#print axioms reject0_2_1
end CurvedJ3.AuditGap
