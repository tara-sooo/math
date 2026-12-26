import audit.Sheets36.A1_5
import audit.Sheets36.B1_5
import audit.Sheets36.T1_5_0
import audit.Sheets36.T1_5_1
import audit.Sheets36.T1_5_2
import audit.Sheets36.T1_5_3

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c1_5keys : c1_5B.all (fun w => c1_5K.contains (signature false w)) = true := by decide +kernel
private theorem c1_5pairs : pairList c1_5A c1_5B = [([5,0,7,4,7,0],[3,3,3,5,7,5]),([5,0,7,4,7,0],[3,5,3,5,3,7]),([5,7,0,4,0,7],[3,3,3,5,7,5]),([5,7,0,4,0,7],[3,5,3,5,3,7])] := by decide +kernel
theorem exclude1_5 : Excludes (table36[1]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨2,2,false⟩,⟨2,1,false⟩] := by
  apply excluded_right (d:=2) (e:=2) (keys:=c1_5K) (us:=c1_5A) (vs:=c1_5B) (by decide +kernel) (by decide +kernel)
  · exact c1_5BCensus
  · exact c1_5keys
  · exact c1_5ACensus
  · rw [c1_5pairs]
    all_goals simp only [List.any_cons,List.any_nil,c1_5reject0,c1_5reject1,c1_5reject2,c1_5reject3,Bool.false_or]
#print axioms exclude1_5

end CurvedJ3.AuditSheets36
