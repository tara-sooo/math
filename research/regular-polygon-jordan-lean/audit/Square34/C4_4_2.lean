import audit.Square34.C4_4_1

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c4_4keys : c4_4A.all (fun w => c4_4K.contains (signature true w)) = true := by decide +kernel
private theorem c4_4pairs : pairList c4_4A c4_4B = [([5,0,5,5],[1,2,1,3,4,3]),([5,0,5,5],[1,2,3,3,1,4]),([5,0,5,5],[1,2,4,3,1,3]),([5,0,5,5],[1,3,2,3,1,4])] := by decide +kernel
theorem exclude4_4 : Excludes (table34[4]!) [⟨1,2,false⟩,⟨0,3,true⟩,⟨3,1,false⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c4_4K) (us:=c4_4A) (vs:=c4_4B) (by decide +kernel) (by decide +kernel)
  · exact c4_4ACensus
  · exact c4_4keys
  · exact c4_4BCensus
  · rw [c4_4pairs]
    all_goals simp only [List.any_cons,List.any_nil,c4_4reject0,c4_4reject1,c4_4reject2,c4_4reject3,Bool.false_or]
#print axioms exclude4_4

end CurvedJ3.AuditSheets34
