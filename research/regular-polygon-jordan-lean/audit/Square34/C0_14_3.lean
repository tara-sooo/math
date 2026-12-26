import audit.Square34.C0_14_2

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_14L6 : strongLayout 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,2,0,4,7,7] [3,0,5,6,3,5] = ⟨3,6,12,#[3,1,0,2,3,3,1,0,2,3,1,2],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,1,1,2,3,4,4,5,5,6,7],#[11,1,2,19,59,59,1,2,19,11,10,10],#[2,3,3,4],#[true,false,false,false],true⟩ := by rfl
theorem c0_14reject6 : joinedTest 3 (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,2,0,4,7,7] [3,0,5,6,3,5] = false := by
  unfold joinedTest
  rw [c0_14L6]
  all_goals decide +kernel
#print axioms c0_14reject6

private theorem c0_14keys : c0_14A.all (fun w => c0_14K.contains (signature true w)) = true := by decide +kernel
private theorem c0_14pairs : pairList c0_14A c0_14B = [([7,0,2,4,7,7],[3,0,6,5,3,5]),([7,0,4,2,7,7],[3,5,0,6,3,5]),([7,0,7,2,7,4],[3,0,3,5,6,5]),([7,0,7,2,7,4],[3,5,0,5,3,6]),([7,2,0,4,7,7],[3,0,5,3,5,6]),([7,2,0,4,7,7],[3,0,5,3,6,5]),([7,2,0,4,7,7],[3,0,5,6,3,5])] := by decide +kernel
theorem exclude0_14 : Excludes (table34[0]!) [⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c0_14K) (us:=c0_14A) (vs:=c0_14B) (by decide +kernel) (by decide +kernel)
  · exact c0_14ACensus
  · exact c0_14keys
  · exact c0_14BCensus
  · rw [c0_14pairs]
    all_goals simp only [List.any_cons,List.any_nil,c0_14reject0,c0_14reject1,c0_14reject2,c0_14reject3,c0_14reject4,c0_14reject5,c0_14reject6,Bool.false_or]
#print axioms exclude0_14

end CurvedJ3.AuditSheets34
