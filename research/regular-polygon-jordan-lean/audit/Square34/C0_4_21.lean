import audit.Square34.C0_4_20

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_4L11 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,5,3,0,5,6,4] = ⟨3,4,12,#[3,1,3,3,1,0,2,1,0,2,3,2],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,6,6,7,7,7],#[11,11,59,59,1,2,10,1,2,19,19,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_4reject11 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,5,3,0,5,6,4] = false := by
  unfold joinedTest
  rw [c0_4L11]
  all_goals decide +kernel
#print axioms c0_4reject11

private theorem c0_4L12 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,5,3,4,6,5,0] = ⟨3,4,12,#[3,1,3,3,1,0,2,1,2,3,2,0],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,6,6,6,7,7],#[11,11,59,59,1,2,10,10,19,19,2,1],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_4reject12 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,5,3,4,6,5,0] = false := by
  unfold joinedTest
  rw [c0_4L12]
  all_goals decide +kernel
#print axioms c0_4reject12

private theorem c0_4L13 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,5,4,5,0,3,6] = ⟨3,4,12,#[3,1,3,3,1,0,2,2,2,0,1,3],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,5,6,6,7,7],#[11,11,59,59,1,2,18,18,2,1,11,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_4reject13 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,5,4,5,0,3,6] = false := by
  unfold joinedTest
  rw [c0_4L13]
  all_goals decide +kernel
#print axioms c0_4reject13

private theorem c0_4L14 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,5,6,5,0,3,4] = ⟨3,4,12,#[3,1,3,3,1,0,2,3,2,0,1,2],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,5,5,6,6,7,7],#[11,11,59,59,1,2,19,19,2,1,10,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_4reject14 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,5,6,5,0,3,4] = false := by
  unfold joinedTest
  rw [c0_4L14]
  all_goals decide +kernel
#print axioms c0_4reject14

private theorem c0_4L15 : strongLayout 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,6,0,3,4,5,5] = ⟨3,4,12,#[3,1,3,3,1,0,3,0,1,2,2,2],#[1,2,3,0,5,6,7,8,9,10,11,4],#[1,1,2,3,4,4,4,4,5,5,6,7],#[11,11,59,59,1,3,3,1,10,18,18,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_4reject15 : joinedTest 3 (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,2,7,7] [3,0,6,0,3,4,5,5] = false := by
  unfold joinedTest
  rw [c0_4L15]
  all_goals decide +kernel
#print axioms c0_4reject15

end CurvedJ3.AuditSheets34
