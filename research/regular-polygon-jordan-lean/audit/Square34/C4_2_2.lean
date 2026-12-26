import audit.Square34.C4_2_1

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c4_2keys : c4_2A.all (fun w => c4_2K.contains (signature true w)) = true := by decide +kernel
private theorem c4_2pairs : pairList c4_2A c4_2B = [([5,2,5,5],[1,0,1,3,4,3]),([5,2,5,5],[1,0,3,4,3,1]),([5,2,5,5],[1,3,0,3,1,4]),([5,2,5,5],[1,3,0,4,1,3])] := by decide +kernel
theorem exclude4_2 : Excludes (table34[4]!) [⟨0,3,false⟩,⟨1,2,true⟩,⟨3,1,false⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c4_2K) (us:=c4_2A) (vs:=c4_2B) (by decide +kernel) (by decide +kernel)
  · exact c4_2ACensus
  · exact c4_2keys
  · exact c4_2BCensus
  · rw [c4_2pairs]
    all_goals simp only [List.any_cons,List.any_nil,c4_2reject0,c4_2reject1,c4_2reject2,c4_2reject3,Bool.false_or]
#print axioms exclude4_2

end CurvedJ3.AuditSheets34
