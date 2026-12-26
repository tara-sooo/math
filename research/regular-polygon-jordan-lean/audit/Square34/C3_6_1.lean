import audit.Square34.C3_6_0

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c3_6keys : c3_6A.all (fun w => c3_6K.contains (signature true w)) = true := by decide +kernel
private theorem c3_6pairs : pairList c3_6A c3_6B = [([5,0,2,5,5],[1,3,1,3,4])] := by decide +kernel
theorem exclude3_6 : Excludes (table34[3]!) [⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,true⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c3_6K) (us:=c3_6A) (vs:=c3_6B) (by decide +kernel) (by decide +kernel)
  · exact c3_6ACensus
  · exact c3_6keys
  · exact c3_6BCensus
  · rw [c3_6pairs]
    all_goals simp only [List.any_cons,List.any_nil,c3_6reject0,Bool.false_or]
#print axioms exclude3_6

end CurvedJ3.AuditSheets34
