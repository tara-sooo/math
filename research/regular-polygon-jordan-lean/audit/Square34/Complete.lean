import audit.Square34.C5_1_0
import audit.Square34.C6_1_0
import audit.Square34.C1_4_0
import audit.Square34.C1_3_1
import audit.Square34.C3_6_1
import audit.Square34.C4_6_1
import audit.Square34.C1_5_1
import audit.Square34.C1_1_1
import audit.Square34.C0_22_2
import audit.Square34.C1_2_2
import audit.Square34.C3_2_2
import audit.Square34.C3_4_2
import audit.Square34.C4_2_2
import audit.Square34.C4_4_2
import audit.Square34.C0_18_3
import audit.Square34.C0_20_3
import audit.Square34.C0_14_3
import audit.Square34.C0_6_4
import audit.Square34.C0_10_6
import audit.Square34.C0_12_6
import audit.Square34.C0_2_23
import audit.Square34.C0_4_23

namespace CurvedJ3.AuditSheets34
open CurvedJ3.AuditGap CurvedJ3.AuditPort
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def assigned34 : List (List Shape × List Occupancy) := [((table34[0]!),[⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩]),((table34[0]!),[⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩]),((table34[0]!),[⟨0,2,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩]),((table34[0]!),[⟨1,1,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩]),((table34[0]!),[⟨1,1,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩]),((table34[0]!),[⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩]),((table34[0]!),[⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩]),((table34[0]!),[⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩]),((table34[0]!),[⟨2,0,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩]),((table34[1]!),[⟨0,2,true⟩,⟨1,2,false⟩,⟨3,2,false⟩]),((table34[1]!),[⟨1,1,true⟩,⟨0,3,false⟩,⟨3,2,false⟩]),((table34[1]!),[⟨1,1,true⟩,⟨1,2,false⟩,⟨3,2,false⟩]),((table34[1]!),[⟨2,0,true⟩,⟨0,3,false⟩,⟨3,2,false⟩]),((table34[1]!),[⟨2,0,true⟩,⟨1,2,false⟩,⟨3,2,false⟩]),((table34[3]!),[⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,true⟩]),((table34[3]!),[⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,true⟩]),((table34[3]!),[⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,true⟩]),((table34[4]!),[⟨0,3,false⟩,⟨1,2,true⟩,⟨3,1,false⟩]),((table34[4]!),[⟨1,2,false⟩,⟨0,3,true⟩,⟨3,1,false⟩]),((table34[4]!),[⟨1,2,false⟩,⟨1,2,true⟩,⟨3,1,false⟩]),((table34[5]!),[⟨1,2,false⟩,⟨3,2,true⟩]),((table34[6]!),[⟨1,2,true⟩,⟨3,2,false⟩])]
private def unknown (sh : List Shape) : Bool := (allocations sh).any (fun ys => allowed ys && !assigned34.contains (sh,ys))
private theorem complete : table34.any unknown=false := by decide +kernel
private def All (xs : List (List Shape × List Occupancy)) := ∀ z∈xs, Excludes z.1 z.2
private theorem nil_rows : All [] := by intro z hz; simp at hz
private theorem cons_row {x : List Shape × List Occupancy} {xs : List (List Shape × List Occupancy)} (one : Excludes x.1 x.2) (tail : All xs) : All (x::xs) := by intro z hz; rcases List.mem_cons.mp hz with rfl|h; exact one; exact tail z h
private theorem proven : All assigned34 := (cons_row (x:=((table34[0]!),[⟨0,2,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩])) exclude0_2 (cons_row (x:=((table34[0]!),[⟨0,2,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩])) exclude0_4 (cons_row (x:=((table34[0]!),[⟨0,2,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩])) exclude0_6 (cons_row (x:=((table34[0]!),[⟨1,1,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩])) exclude0_10 (cons_row (x:=((table34[0]!),[⟨1,1,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩])) exclude0_12 (cons_row (x:=((table34[0]!),[⟨1,1,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩])) exclude0_14 (cons_row (x:=((table34[0]!),[⟨2,0,true⟩,⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,false⟩])) exclude0_18 (cons_row (x:=((table34[0]!),[⟨2,0,true⟩,⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,false⟩])) exclude0_20 (cons_row (x:=((table34[0]!),[⟨2,0,true⟩,⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,false⟩])) exclude0_22 (cons_row (x:=((table34[1]!),[⟨0,2,true⟩,⟨1,2,false⟩,⟨3,2,false⟩])) exclude1_1 (cons_row (x:=((table34[1]!),[⟨1,1,true⟩,⟨0,3,false⟩,⟨3,2,false⟩])) exclude1_2 (cons_row (x:=((table34[1]!),[⟨1,1,true⟩,⟨1,2,false⟩,⟨3,2,false⟩])) exclude1_3 (cons_row (x:=((table34[1]!),[⟨2,0,true⟩,⟨0,3,false⟩,⟨3,2,false⟩])) exclude1_4 (cons_row (x:=((table34[1]!),[⟨2,0,true⟩,⟨1,2,false⟩,⟨3,2,false⟩])) exclude1_5 (cons_row (x:=((table34[3]!),[⟨0,3,false⟩,⟨1,2,false⟩,⟨3,1,true⟩])) exclude3_2 (cons_row (x:=((table34[3]!),[⟨1,2,false⟩,⟨0,3,false⟩,⟨3,1,true⟩])) exclude3_4 (cons_row (x:=((table34[3]!),[⟨1,2,false⟩,⟨1,2,false⟩,⟨3,1,true⟩])) exclude3_6 (cons_row (x:=((table34[4]!),[⟨0,3,false⟩,⟨1,2,true⟩,⟨3,1,false⟩])) exclude4_2 (cons_row (x:=((table34[4]!),[⟨1,2,false⟩,⟨0,3,true⟩,⟨3,1,false⟩])) exclude4_4 (cons_row (x:=((table34[4]!),[⟨1,2,false⟩,⟨1,2,true⟩,⟨3,1,false⟩])) exclude4_6 (cons_row (x:=((table34[5]!),[⟨1,2,false⟩,⟨3,2,true⟩])) exclude5_1 (cons_row (x:=((table34[6]!),[⟨1,2,true⟩,⟨3,2,false⟩])) exclude6_1 nil_rows))))))))))))))))))))))
theorem all_excluded34 {sh : List Shape} {ys : List Occupancy} (hst : sh∈table34) (hs : ys∈allocations sh) : Excludes sh ys := by
  cases h : allowed ys with
  | false => exact exclude_banned h
  | true =>
    apply proven (sh,ys)
    by_contra bad
    have hu : unknown sh=true := List.any_eq_true.mpr ⟨ys,hs,by simp [h,bad]⟩
    exact Bool.false_ne_true (complete.symm.trans (List.any_eq_true.mpr ⟨sh,hst,hu⟩))
#print axioms all_excluded34
end CurvedJ3.AuditSheets34
