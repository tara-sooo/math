import audit.Square34.C0_20_1

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_20L2 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,2,0,7,7] [3,4,6,5,3,5] = ⟨3,6,12,#[3,0,1,0,3,3,1,2,3,2,1,2],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,1,1,2,3,4,4,4,5,6,7],#[3,1,1,3,59,59,10,19,19,10,10,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_20reject2 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,2,0,7,7] [3,4,6,5,3,5] = false := by
  unfold joinedTest
  rw [c0_20L2]
  all_goals decide +kernel
#print axioms c0_20reject2

private theorem c0_20L3 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,2,0,7,7] [3,5,4,5,3,6] = ⟨3,6,12,#[3,0,1,0,3,3,1,2,2,2,1,3],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,1,1,2,3,4,5,5,6,7,7],#[3,1,1,3,59,59,10,18,18,10,11,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_20reject3 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,2,0,7,7] [3,5,4,5,3,6] = false := by
  unfold joinedTest
  rw [c0_20L3]
  all_goals decide +kernel
#print axioms c0_20reject3

private theorem c0_20L4 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,7,0,7,2] [3,4,3,5,6,5] = ⟨3,6,12,#[3,0,3,0,3,1,1,2,1,2,3,2],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,2,2,3,3,4,4,5,6,6,7],#[3,3,3,3,11,11,10,10,10,19,19,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_20reject4 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,7,0,7,2] [3,4,3,5,6,5] = false := by
  unfold joinedTest
  rw [c0_20L4]
  all_goals decide +kernel
#print axioms c0_20reject4

private theorem c0_20L5 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,7,0,7,2] [3,4,5,5,3,6] = ⟨3,6,12,#[3,0,3,0,3,1,1,2,2,2,1,3],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,2,2,3,3,4,4,5,6,7,7],#[3,3,3,3,11,11,10,18,18,10,11,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_20reject5 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,7,0,7,2] [3,4,5,5,3,6] = false := by
  unfold joinedTest
  rw [c0_20L5]
  all_goals decide +kernel
#print axioms c0_20reject5

private theorem c0_20L6 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,7,0,7,2] [3,4,6,5,3,5] = ⟨3,6,12,#[3,0,3,0,3,1,1,2,3,2,1,2],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,2,2,3,3,4,4,4,5,6,7],#[3,3,3,3,11,11,10,19,19,10,10,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_20reject6 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,7,0,7,2] [3,4,6,5,3,5] = false := by
  unfold joinedTest
  rw [c0_20L6]
  all_goals decide +kernel
#print axioms c0_20reject6

end CurvedJ3.AuditSheets34
