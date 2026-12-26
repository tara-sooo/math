import audit.Square34.C0_22_1

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_22keys : c0_22B.all (fun w => c0_22K.contains (signature false w)) = true := by decide +kernel
private theorem c0_22pairs : pairList c0_22A c0_22B = [([7,0,7,0,7,2,4],[3,5,3,5,6])] := by decide +kernel
theorem exclude0_22 : Excludes (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] := by
  apply excluded_right (d:=2) (e:=2) (keys:=c0_22K) (us:=c0_22A) (vs:=c0_22B) (by decide +kernel) (by decide +kernel)
  · exact c0_22BCensus
  · exact c0_22keys
  · exact c0_22ACensus
  · rw [c0_22pairs]
    all_goals simp only [List.any_cons,List.any_nil,c0_22reject0,Bool.false_or]
#print axioms exclude0_22

end CurvedJ3.AuditSheets34
