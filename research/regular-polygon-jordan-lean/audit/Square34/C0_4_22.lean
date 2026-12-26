import audit.Square34.C0_4_21

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_4L16 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,6,0,3,5,4,5] = ⟨3,4,12,#[3,1,3,3,1,0,3,0,1,2,2,2],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,4,4,5,6,6,7],#[11,11,59,59,1,3,3,1,10,18,18,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_4reject16 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,6,0,3,5,4,5] = false := by
  unfold joinedTest
  rw [c0_4L16]
  all_goals decide +kernel
#print axioms c0_4reject16

private theorem c0_4L17 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,4,0,5,0,5,3,6] = ⟨3,4,12,#[3,1,3,3,1,2,0,2,0,2,1,3],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,4,5,5,6,7,7],#[11,11,59,59,10,2,2,2,2,10,11,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_4reject17 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,4,0,5,0,5,3,6] = false := by
  unfold joinedTest
  rw [c0_4L17]
  all_goals decide +kernel
#print axioms c0_4reject17

private theorem c0_4L18 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,4,0,6,0,5,3,5] = ⟨3,4,12,#[3,1,3,3,1,2,0,3,0,2,1,2],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,4,4,4,5,6,7],#[11,11,59,59,10,2,3,3,2,10,10,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_4reject18 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,4,0,6,0,5,3,5] = false := by
  unfold joinedTest
  rw [c0_4L18]
  all_goals decide +kernel
#print axioms c0_4reject18

private theorem c0_4L19 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,4,3,5,0,6,0,5] = ⟨3,4,12,#[3,1,3,3,1,2,1,2,0,3,0,2],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,6,6,6,6,7],#[11,11,59,59,10,10,10,2,3,3,2,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_4reject19 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,4,3,5,0,6,0,5] = false := by
  unfold joinedTest
  rw [c0_4L19]
  all_goals decide +kernel
#print axioms c0_4reject19

private theorem c0_4L20 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,5,0,4,0,5,3,6] = ⟨3,4,12,#[3,1,3,3,1,2,0,2,0,2,1,3],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,5,5,5,5,6,7,7],#[11,11,59,59,10,2,2,2,2,10,11,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_4reject20 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,5,0,4,0,5,3,6] = false := by
  unfold joinedTest
  rw [c0_4L20]
  all_goals decide +kernel
#print axioms c0_4reject20

end CurvedJ3.AuditSheets34
