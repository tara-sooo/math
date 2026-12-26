import audit.Square34.C0_2_20

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_2L11 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,2,6,3,5,0] = ⟨3,4,12,#[3,2,3,3,1,0,2,1,3,1,2,0],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,5,5,6,7,7],#[19,19,59,59,1,2,10,11,11,10,2,1],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_2reject11 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,2,6,3,5,0] = false := by
  unfold joinedTest
  rw [c0_2L11]
  all_goals decide +kernel
#print axioms c0_2reject11

private theorem c0_2L12 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,3,5,0,2,6] = ⟨3,4,12,#[3,2,3,3,1,0,2,1,2,0,1,3],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,6,7,7,7,7],#[19,19,59,59,1,2,10,10,2,1,11,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_2reject12 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,3,5,0,2,6] = false := by
  unfold joinedTest
  rw [c0_2L12]
  all_goals decide +kernel
#print axioms c0_2reject12

private theorem c0_2L13 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,3,6,2,0,5] = ⟨3,4,12,#[3,2,3,3,1,0,2,1,3,1,0,2],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,6,6,6,6,7],#[19,19,59,59,1,2,10,11,11,1,2,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_2reject13 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,3,6,2,0,5] = false := by
  unfold joinedTest
  rw [c0_2L13]
  all_goals decide +kernel
#print axioms c0_2reject13

private theorem c0_2L14 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,6,5,0,2,3] = ⟨3,4,12,#[3,2,3,3,1,0,2,3,2,0,1,1],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,5,6,6,6,7],#[19,19,59,59,1,2,19,19,2,1,9,9],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_2reject14 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,6,5,0,2,3] = false := by
  unfold joinedTest
  rw [c0_2L14]
  all_goals decide +kernel
#print axioms c0_2reject14

private theorem c0_2L15 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,6,5,0,3,2] = ⟨3,4,12,#[3,2,3,3,1,0,2,3,2,0,1,1],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,5,6,6,7,7],#[19,19,59,59,1,2,19,19,2,1,9,9],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_2reject15 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,4,7,7] [3,0,5,6,5,0,3,2] = false := by
  unfold joinedTest
  rw [c0_2L15]
  all_goals decide +kernel
#print axioms c0_2reject15

end CurvedJ3.AuditSheets34
