import audit.Square34.C0_18_2

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_18L7 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,7,0,7,4] [3,5,2,6,3,5] = ⟨3,6,12,#[3,0,3,0,3,2,1,2,1,3,1,2],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,2,2,3,3,4,5,5,5,6,7],#[3,3,3,3,19,19,10,10,11,11,10,10],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_18reject7 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] [7,0,7,0,7,4] [3,5,2,6,3,5] = false := by
  unfold joinedTest
  rw [c0_18L7]
  all_goals decide +kernel
#print axioms c0_18reject7

private theorem c0_18keys : c0_18A.all (fun w => c0_18K.contains (signature true w)) = true := by decide +kernel
private theorem c0_18pairs : pairList c0_18A c0_18B = [([7,0,4,0,7,7],[3,2,3,5,6,5]),([7,0,4,0,7,7],[3,2,5,6,5,3]),([7,0,4,0,7,7],[3,5,2,5,3,6]),([7,0,4,0,7,7],[3,5,2,6,3,5]),([7,0,7,0,7,4],[3,2,3,5,6,5]),([7,0,7,0,7,4],[3,2,5,6,5,3]),([7,0,7,0,7,4],[3,5,2,5,3,6]),([7,0,7,0,7,4],[3,5,2,6,3,5])] := by decide +kernel
theorem exclude0_18 : Excludes (table34[0]!) [⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c0_18K) (us:=c0_18A) (vs:=c0_18B) (by decide +kernel) (by decide +kernel)
  · exact c0_18ACensus
  · exact c0_18keys
  · exact c0_18BCensus
  · rw [c0_18pairs]
    all_goals simp only [List.any_cons,List.any_nil,c0_18reject0,c0_18reject1,c0_18reject2,c0_18reject3,c0_18reject4,c0_18reject5,c0_18reject6,c0_18reject7,Bool.false_or]
#print axioms exclude0_18

end CurvedJ3.AuditSheets34
