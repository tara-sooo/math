import audit.GapFast

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c1_5L0 : strongLayout 3 (table36[1]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨2,2,false⟩,⟨2,1,false⟩] [5,0,7,4,7,0] [3,3,3,5,7,5] = ⟨3,6,12,#[2,0,3,2,3,0,1,1,1,2,3,2],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,2,2,3,3,4,5,6,7,8,9],#[2,3,19,19,3,2,9,9,10,19,19,10],#[2,3,4,3],#[true,false,false,false],false⟩ := by rfl
theorem c1_5reject0 : joinedTest 3 (table36[1]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨2,2,false⟩,⟨2,1,false⟩] [5,0,7,4,7,0] [3,3,3,5,7,5] = false := by
  unfold joinedTest
  rw [c1_5L0]
  all_goals decide +kernel
#print axioms c1_5reject0

end CurvedJ3.AuditSheets36
