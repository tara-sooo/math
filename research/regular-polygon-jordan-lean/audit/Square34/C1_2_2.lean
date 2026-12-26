import audit.Square34.C1_2_1

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c1_2keys : c1_2A.all (fun w => c1_2K.contains (signature true w)) = true := by decide +kernel
private theorem c1_2pairs : pairList c1_2A c1_2B = [([5,0,5,5],[3,0,2,5,3,5]),([5,0,5,5],[3,0,3,5,2,5]),([5,0,5,5],[3,2,3,5,0,5]),([5,0,5,5],[3,2,5,0,5,3])] := by decide +kernel
theorem exclude1_2 : Excludes (table34[1]!) [⟨1,1,true⟩,⟨0,3,false⟩,⟨3,2,false⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c1_2K) (us:=c1_2A) (vs:=c1_2B) (by decide +kernel) (by decide +kernel)
  · exact c1_2ACensus
  · exact c1_2keys
  · exact c1_2BCensus
  · rw [c1_2pairs]
    all_goals simp only [List.any_cons,List.any_nil,c1_2reject0,c1_2reject1,c1_2reject2,c1_2reject3,Bool.false_or]
#print axioms exclude1_2

end CurvedJ3.AuditSheets34
