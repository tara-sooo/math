import audit.Square34.C0_6_3

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_6keys : c0_6A.all (fun w => c0_6K.contains (signature true w)) = true := by decide +kernel
private theorem c0_6pairs : pairList c0_6A c0_6B = [([7,2,4,7,7],[3,0,3,5,0,5,6]),([7,2,4,7,7],[3,0,5,0,3,5,6]),([7,2,4,7,7],[3,0,5,3,0,5,6]),([7,2,4,7,7],[3,0,5,3,6,5,0])] := by decide +kernel
theorem exclude0_6 : Excludes (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c0_6K) (us:=c0_6A) (vs:=c0_6B) (by decide +kernel) (by decide +kernel)
  · exact c0_6ACensus
  · exact c0_6keys
  · exact c0_6BCensus
  · rw [c0_6pairs]
    all_goals simp only [List.any_cons,List.any_nil,c0_6reject0,c0_6reject1,c0_6reject2,c0_6reject3,Bool.false_or]
#print axioms exclude0_6

end CurvedJ3.AuditSheets34
