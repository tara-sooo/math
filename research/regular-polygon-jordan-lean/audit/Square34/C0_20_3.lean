import audit.Square34.C0_20_2

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem c0_20L7 : strongLayout 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,7,0,7,2] [3,5,4,5,3,6] = ⟨3,6,12,#[3,0,3,0,3,1,1,2,2,2,1,3],#[1,2,3,4,5,0,7,8,9,10,11,6],#[1,1,2,2,3,3,4,5,5,6,7,7],#[3,3,3,3,11,11,10,18,18,10,11,11],#[2,3,3,4],#[true,false,false,false],false⟩ := by rfl
theorem c0_20reject7 : joinedTest 3 (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] [7,0,7,0,7,2] [3,5,4,5,3,6] = false := by
  unfold joinedTest
  rw [c0_20L7]
  all_goals decide +kernel
#print axioms c0_20reject7

private theorem c0_20keys : c0_20A.all (fun w => c0_20K.contains (signature true w)) = true := by decide +kernel
private theorem c0_20pairs : pairList c0_20A c0_20B = [([7,0,2,0,7,7],[3,4,3,5,6,5]),([7,0,2,0,7,7],[3,4,5,5,3,6]),([7,0,2,0,7,7],[3,4,6,5,3,5]),([7,0,2,0,7,7],[3,5,4,5,3,6]),([7,0,7,0,7,2],[3,4,3,5,6,5]),([7,0,7,0,7,2],[3,4,5,5,3,6]),([7,0,7,0,7,2],[3,4,6,5,3,5]),([7,0,7,0,7,2],[3,5,4,5,3,6])] := by decide +kernel
theorem exclude0_20 : Excludes (table34[0]!) [⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩] := by
  apply excluded_left (d:=2) (e:=2) (keys:=c0_20K) (us:=c0_20A) (vs:=c0_20B) (by decide +kernel) (by decide +kernel)
  · exact c0_20ACensus
  · exact c0_20keys
  · exact c0_20BCensus
  · rw [c0_20pairs]
    all_goals simp only [List.any_cons,List.any_nil,c0_20reject0,c0_20reject1,c0_20reject2,c0_20reject3,c0_20reject4,c0_20reject5,c0_20reject6,c0_20reject7,Bool.false_or]
#print axioms exclude0_20

end CurvedJ3.AuditSheets34
