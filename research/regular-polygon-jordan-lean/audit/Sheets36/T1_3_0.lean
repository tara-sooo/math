import audit.GapFast

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c1_3L0 : strongLayout 3 (table36[1]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨2,2,false⟩,⟨2,1,false⟩] [5,7,0,4,7] [3,3,3,5,0,7,5] = ⟨3,5,12,#[2,3,0,2,3,1,1,1,2,0,3,2],#[1,2,3,4,0,6,7,8,9,10,11,5],#[1,2,2,2,3,4,5,6,7,7,8,9],#[51,3,2,19,51,9,9,10,2,3,19,10],#[2,3,4,3],#[true,false,false,false],true⟩ := by rfl
theorem c1_3reject0 : joinedTest 3 (table36[1]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨2,2,false⟩,⟨2,1,false⟩] [5,7,0,4,7] [3,3,3,5,0,7,5] = false := by
  unfold joinedTest
  rw [c1_3L0]
  all_goals decide +kernel
#print axioms c1_3reject0

end CurvedJ3.AuditSheets36
