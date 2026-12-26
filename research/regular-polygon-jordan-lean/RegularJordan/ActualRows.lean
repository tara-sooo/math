import RegularJordan.ActualBudget
import RegularJordan.ActualTipBudget
import RegularJordan.ActualHorizontalLedger
import RegularJordan.ActualHorizontalBound
import CurvedJ3.WeakClassification

/-! One row for each actual geometric component. The enumeration is a
list of genuine component classes; repeated shapes are never collapsed. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Accounting
open Set CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics HLevel
open CurvedJ3.CellLedger
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

def row (m : Bool → Finset Plane) (p : Pieces d) : Cell :=
  ⟨tipCount p false m,tipCount p true m,units p false,units p true,
    flatCount p false m+flatCount p true m⟩
def labels (d : System D) : List (Component d) := (Finset.univ : Finset (Component d)).toList
def rows (d : System D) (m : Bool → Finset Plane) : List Cell :=
  (labels d).map (fun c=>row m c.out)
theorem total_apply (m : Bool → Finset Plane) (f : Cell→ℕ) :
    total f (rows d m)= ∑ c : Component d,f (row m c.out) := by
  unfold total rows labels
  rw [List.map_map]
  exact Finset.sum_map_toList _ _

variable {m : Bool → Finset Plane}
variable (keep : Retains d m) (sides : ∀ b,Cap.Sides d m b)
variable (ext : ∀ b x,x∈m b→x∈(Dynamics.host X Y b).extremePoints ℝ)

include keep sides ext

theorem boundary_gap_count (p : Pieces d) :
    BoundaryCount (row m p)=Nat.card (Cap.Gaps p false)+Nat.card (Cap.Gaps p true) := by
  rw [gap_count_of_tips p false keep (sides false) (ext false),gap_count_of_tips p true keep (sides true) (ext true)]
  simp only [BoundaryCount, row]
  omega

theorem negative_iff (p : Pieces d) (extra : Bool→Finset Plane) :
    Negative (row m p) ↔ residualChi p extra<0 := by
  have e := local_ledger_euler p keep sides ext extra
  simp only [Negative, BoundaryCount, Resource, row]
  omega

theorem true_valid {s t : ℕ} (p : Pieces d) (extra : Bool→Finset Plane)
    (angle : WeakAngle s t (row m p)) : WeakValid s t (row m p) := by
  have e := local_ledger_euler p keep sides ext extra
  have ub := chi_le_one p extra keep (sides false)
  have gap := boundary_gap_count keep sides ext p
  have seen := gap_positive p (Cap.at_most_one_whole p keep (sides false))
  refine ⟨angle,?_,?_,by rw [gap]; exact seen,?_⟩
  · simp only [BoundaryCount, Resource, row]
    omega
  · simp only [BoundaryCount, Resource, row]
    omega
  · intro h
    rw [gap]
    exact tip_free_bound p keep sides ext h

/-- Of the data here, only the local straight-collar angle congruence
is not produced inside the Jordan accounting lemmas. -/
theorem classify {s t : ℕ} (hs : 3 ≤ s) (hst : s<t)
    (rim : ∀ b x,x∈m b→x∈Cap.rim d b) (cntS : (m false).card=s) (cntT : (m true).card=t)
    (extra : Bool→Finset Plane) (angle : ∀ p : Pieces d,WeakAngle s t (row m p))
    (neg : ∃ c : Component d,residualChi c.out extra<0) :
    Exceptional s t 4 ∧ ∃ T∈candidateLedgers s t,
      ((rows d m).map shape).Perm (T.map shape) := by
  have rs : total Cell.r (rows d m)=s :=
    (total_apply (d := d) m Cell.r).trans ((tip_budget false keep (sides false) (rim false) (ext false)).trans cntS)
  have rt : total Cell.v (rows d m)=t :=
    (total_apply (d := d) m Cell.v).trans ((tip_budget true keep (sides true) (rim true) (ext true)).trans cntT)
  have bp : total Cell.p (rows d m)=4 := (total_apply (d := d) m Cell.p).trans (by_component d false)
  have bq : total Cell.q (rows d m)=4 := (total_apply (d := d) m Cell.q).trans (by_component d true)
  refine weak_negative_classification hs hst (Or.inr rfl) (rows d m) ?_ rs rt (by omega) ?_
  · rintro a ha
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    exact true_valid keep sides ext c.out extra (angle c.out)
  · obtain ⟨c,hc⟩ := neg
    exact ⟨row m c.out,List.mem_map.mpr ⟨c,by simp [labels],rfl⟩,
      (negative_iff keep sides ext c.out extra).mpr hc⟩

#print axioms true_valid
#print axioms classify
end RegularJordan.ActualSlots.Accounting
