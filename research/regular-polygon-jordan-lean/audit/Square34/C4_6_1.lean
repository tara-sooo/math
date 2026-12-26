import audit.Square34.C4_6_0

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c4_6keys : c4_6A.all (fun w => c4_6K.contains (signature true w)) = true := by decide +kernel
private theorem c4_6pairs : pairList c4_6A c4_6B = [([5,0,2,5,5],[1,3,1,3,4])] := by decide +kernel
theorem exclude4_6 : Excludes (table34[4]!) [⟨1,2,false⟩,⟨1,2,true⟩,⟨3,1,false⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c4_6K) (us:=c4_6A) (vs:=c4_6B) (by decide +kernel) (by decide +kernel)
  · exact c4_6ACensus
  · exact c4_6keys
  · exact c4_6BCensus
  · rw [c4_6pairs]
    all_goals simp only [List.any_cons,List.any_nil,c4_6reject0,Bool.false_or]
#print axioms exclude4_6

end CurvedJ3.AuditSheets34
