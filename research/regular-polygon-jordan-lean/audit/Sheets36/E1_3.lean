import audit.Sheets36.A1_3
import audit.Sheets36.B1_3
import audit.Sheets36.T1_3_0

namespace CurvedJ3.AuditSheets36
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c1_3keys : c1_3A.all (fun w => c1_3K.contains (signature true w)) = true := by decide +kernel
private theorem c1_3pairs : pairList c1_3A c1_3B = [([5,7,0,4,7],[3,3,3,5,0,7,5])] := by decide +kernel
theorem exclude1_3 : Excludes (table36[1]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨2,2,false⟩,⟨2,1,false⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c1_3K) (us:=c1_3A) (vs:=c1_3B) (by decide +kernel) (by decide +kernel)
  · exact c1_3ACensus
  · exact c1_3keys
  · exact c1_3BCensus
  · rw [c1_3pairs]
    all_goals simp only [List.any_cons,List.any_nil,c1_3reject0,Bool.false_or]
#print axioms exclude1_3

end CurvedJ3.AuditSheets36
