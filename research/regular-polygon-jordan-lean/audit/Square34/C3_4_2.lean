import audit.Square34.C3_4_1

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c3_4keys : c3_4A.all (fun w => c3_4K.contains (signature true w)) = true := by decide +kernel
private theorem c3_4pairs : pairList c3_4A c3_4B = [([5,0,5,5],[1,2,1,3,4,3]),([5,0,5,5],[1,2,3,3,1,4]),([5,0,5,5],[1,2,4,3,1,3]),([5,0,5,5],[1,3,2,3,1,4])] := by decide +kernel
theorem exclude3_4 : Excludes (table34[3]!) [⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,true⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c3_4K) (us:=c3_4A) (vs:=c3_4B) (by decide +kernel) (by decide +kernel)
  · exact c3_4ACensus
  · exact c3_4keys
  · exact c3_4BCensus
  · rw [c3_4pairs]
    all_goals simp only [List.any_cons,List.any_nil,c3_4reject0,c3_4reject1,c3_4reject2,c3_4reject3,Bool.false_or]
#print axioms exclude3_4

end CurvedJ3.AuditSheets34
