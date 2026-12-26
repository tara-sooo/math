import audit.Square34.C0_2_22

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_2keys : c0_2A.all (fun w => c0_2K.contains (signature true w)) = true := by decide +kernel
private theorem c0_2pairs : pairList c0_2A c0_2B = [([7,4,7,7],[3,0,2,0,3,5,6,5]),([7,4,7,7],[3,0,2,5,0,5,3,6]),([7,4,7,7],[3,0,2,5,6,5,3,0]),([7,4,7,7],[3,0,2,6,3,5,0,5]),([7,4,7,7],[3,0,3,5,0,5,2,6]),([7,4,7,7],[3,0,5,0,2,5,3,6]),([7,4,7,7],[3,0,5,0,2,6,3,5]),([7,4,7,7],[3,0,5,0,3,5,2,6]),([7,4,7,7],[3,0,5,2,0,5,3,6]),([7,4,7,7],[3,0,5,2,5,0,3,6]),([7,4,7,7],[3,0,5,2,6,3,0,5]),([7,4,7,7],[3,0,5,2,6,3,5,0]),([7,4,7,7],[3,0,5,3,5,0,2,6]),([7,4,7,7],[3,0,5,3,6,2,0,5]),([7,4,7,7],[3,0,5,6,5,0,2,3]),([7,4,7,7],[3,0,5,6,5,0,3,2]),([7,4,7,7],[3,0,6,0,2,5,3,5]),([7,4,7,7],[3,0,6,0,3,5,2,5]),([7,4,7,7],[3,2,3,5,0,6,0,5]),([7,4,7,7],[3,2,5,0,6,0,5,3]),([7,4,7,7],[3,5,0,2,0,5,3,6])] := by decide +kernel
theorem exclude0_2 : Excludes (table34[0]!) [⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] := by
  apply excluded_left (d:=2) (e:=3) (keys:=c0_2K) (us:=c0_2A) (vs:=c0_2B) (by decide +kernel) (by decide +kernel)
  · exact c0_2ACensus
  · exact c0_2keys
  · exact c0_2BCensus
  · rw [c0_2pairs]
    all_goals simp only [List.any_cons,List.any_nil,c0_2reject0,c0_2reject1,c0_2reject2,c0_2reject3,c0_2reject4,c0_2reject5,c0_2reject6,c0_2reject7,c0_2reject8,c0_2reject9,c0_2reject10,c0_2reject11,c0_2reject12,c0_2reject13,c0_2reject14,c0_2reject15,c0_2reject16,c0_2reject17,c0_2reject18,c0_2reject19,c0_2reject20,Bool.false_or]
#print axioms exclude0_2

end CurvedJ3.AuditSheets34
