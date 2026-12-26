import audit.Square34.C0_6_2

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_6L0 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,2,4,7,7] [3,0,3,5,0,5,6] = ⟨3,5,12,#[3,1,2,3,3,1,0,1,2,0,2,3],#[1,2,3,4,0,6,7,8,9,10,11,5],#[1,1,1,2,3,4,4,5,6,6,7,7],#[11,10,19,59,59,1,1,10,2,2,19,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_6reject0 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,2,4,7,7] [3,0,3,5,0,5,6] = false := by
  unfold joinedTest
  rw [c0_6L0]
  all_goals decide +kernel
#print axioms c0_6reject0

private theorem c0_6L1 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,2,4,7,7] [3,0,5,0,3,5,6] = ⟨3,5,12,#[3,1,2,3,3,1,0,2,0,1,2,3],#[1,2,3,4,0,6,7,8,9,10,11,5],#[1,1,1,2,3,4,4,5,5,6,7,7],#[11,10,19,59,59,1,2,2,1,10,19,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_6reject1 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,2,4,7,7] [3,0,5,0,3,5,6] = false := by
  unfold joinedTest
  rw [c0_6L1]
  all_goals decide +kernel
#print axioms c0_6reject1

private theorem c0_6L2 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,2,4,7,7] [3,0,5,3,0,5,6] = ⟨3,5,12,#[3,1,2,3,3,1,0,2,1,0,2,3],#[1,2,3,4,0,6,7,8,9,10,11,5],#[1,1,1,2,3,4,4,5,6,6,7,7],#[11,10,19,59,59,1,2,10,1,2,19,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_6reject2 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,2,4,7,7] [3,0,5,3,0,5,6] = false := by
  unfold joinedTest
  rw [c0_6L2]
  all_goals decide +kernel
#print axioms c0_6reject2

private theorem c0_6L3 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,2,4,7,7] [3,0,5,3,6,5,0] = ⟨3,5,12,#[3,1,2,3,3,1,0,2,1,3,2,0],#[1,2,3,4,0,6,7,8,9,10,11,5],#[1,1,1,2,3,4,4,5,6,6,7,7],#[11,10,19,59,59,1,2,10,11,19,2,1],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_6reject3 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,2,4,7,7] [3,0,5,3,6,5,0] = false := by
  unfold joinedTest
  rw [c0_6L3]
  all_goals decide +kernel
#print axioms c0_6reject3

end CurvedJ3.AuditSheets34
