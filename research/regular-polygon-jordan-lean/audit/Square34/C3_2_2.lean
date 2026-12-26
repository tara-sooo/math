import audit.Square34.C3_2_1

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c3_2keys : c3_2A.all (fun w => c3_2K.contains (signature true w)) = true := by decide +kernel
private theorem c3_2pairs : pairList c3_2A c3_2B = [([5,2,5,5],[1,0,1,3,4,3]),([5,2,5,5],[1,0,3,4,3,1]),([5,2,5,5],[1,3,0,3,1,4]),([5,2,5,5],[1,3,0,4,1,3])] := by decide +kernel
theorem exclude3_2 : Excludes (table34[3]!) [⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,true⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c3_2K) (us:=c3_2A) (vs:=c3_2B) (by decide +kernel) (by decide +kernel)
  · exact c3_2ACensus
  · exact c3_2keys
  · exact c3_2BCensus
  · rw [c3_2pairs]
    all_goals simp only [List.any_cons,List.any_nil,c3_2reject0,c3_2reject1,c3_2reject2,c3_2reject3,Bool.false_or]
#print axioms exclude3_2

end CurvedJ3.AuditSheets34
