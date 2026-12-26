import audit.Square34.C0_4_22

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_4keys : c0_4A.all (fun w => c0_4K.contains (signature true w)) = true := by decide +kernel
private theorem c0_4pairs : pairList c0_4A c0_4B = [([7,2,7,7],[3,0,3,4,0,5,6,5]),([7,2,7,7],[3,0,3,4,6,5,0,5]),([7,2,7,7],[3,0,3,5,0,4,6,5]),([7,2,7,7],[3,0,4,0,3,5,6,5]),([7,2,7,7],[3,0,4,3,0,5,6,5]),([7,2,7,7],[3,0,4,3,5,6,5,0]),([7,2,7,7],[3,0,4,5,5,0,3,6]),([7,2,7,7],[3,0,4,6,5,0,3,5]),([7,2,7,7],[3,0,4,6,5,3,0,5]),([7,2,7,7],[3,0,4,6,5,3,5,0]),([7,2,7,7],[3,0,5,0,3,4,6,5]),([7,2,7,7],[3,0,5,3,0,5,6,4]),([7,2,7,7],[3,0,5,3,4,6,5,0]),([7,2,7,7],[3,0,5,4,5,0,3,6]),([7,2,7,7],[3,0,5,6,5,0,3,4]),([7,2,7,7],[3,0,6,0,3,4,5,5]),([7,2,7,7],[3,0,6,0,3,5,4,5]),([7,2,7,7],[3,4,0,5,0,5,3,6]),([7,2,7,7],[3,4,0,6,0,5,3,5]),([7,2,7,7],[3,4,3,5,0,6,0,5]),([7,2,7,7],[3,5,0,4,0,5,3,6])] := by decide +kernel
theorem exclude0_4 : Excludes (table34[0]!) [⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] := by
  apply excluded_left (d:=2) (e:=3) (keys:=c0_4K) (us:=c0_4A) (vs:=c0_4B) (by decide +kernel) (by decide +kernel)
  · exact c0_4ACensus
  · exact c0_4keys
  · exact c0_4BCensus
  · rw [c0_4pairs]
    all_goals simp only [List.any_cons,List.any_nil,c0_4reject0,c0_4reject1,c0_4reject2,c0_4reject3,c0_4reject4,c0_4reject5,c0_4reject6,c0_4reject7,c0_4reject8,c0_4reject9,c0_4reject10,c0_4reject11,c0_4reject12,c0_4reject13,c0_4reject14,c0_4reject15,c0_4reject16,c0_4reject17,c0_4reject18,c0_4reject19,c0_4reject20,Bool.false_or]
#print axioms exclude0_4

end CurvedJ3.AuditSheets34
