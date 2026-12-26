import RegularJordan.ActualHorizontalSiteOwners
import RegularJordan.ActualIncidenceGraph
import RegularJordan.ActualCapAccess
/-! An actual component cannot consist only of a single unused owner:
every uncut owner meets a *different* owner at a true multi-site, at
which every owner's retained part survives. No assumption about finite
length/tangents or about connectivity of abstract boundary flags occurs. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

/-- In any actual component with ≤1 whole-owner slot there is a genuine
residual rectangle. In particular a component cannot be entirely hidden
from all the two-ended trim data merely because its chosen slot was whole. -/
theorem rectangle_nonempty (p : Pieces d) (one : Nat.card (Graph.Whole p)≤1) :
    Nonempty (Rect.Selected p) := by
  classical
  rcases isEmpty_or_nonempty (Index d p.1) with no|yes
  · let b := false
    have H := partition D b
    obtain ⟨x,site,_,_,xf,_,_⟩ := Physical.two_anchors H (d.cuts b) p.1
    have own : x∈placed d b p := by
      refine ⟨x,?_,rfl⟩
      change x∈(parts d p.1).part p.2
      rw [((parts d p.1).whole no).2 p.2]
      exact xf
    have lv : x∈level p b := (in_level p b x).mpr ⟨p,.refl,own⟩
    obtain ⟨j,ji,hj⟩ := distinct_at_site b xf site
    obtain ⟨q,hq,qx⟩ := every_owner_at_site b hj site
    have pq := linked_of_placed lv qx
    rcases isEmpty_or_nonempty (Index d q.1) with no'|yes'
    · let w : Graph.Whole p := ⟨⟨p,.refl⟩,no⟩
      let z : Graph.Whole p := ⟨⟨q,pq⟩,no'⟩
      have ne : z≠w := fun e => ji (hq.symm.trans (congrArg (fun t : Graph.Whole p => t.1.1.1) e))
      letI := Fintype.ofFinite (Graph.Whole p)
      have ge := Finset.card_le_univ ({z,w} : Finset (Graph.Whole p))
      rw [Finset.card_pair ne,← Nat.card_eq_fintype_card] at ge
      omega
    · exact ⟨⟨⟨q,yes'⟩,pq⟩⟩
  · exact ⟨⟨⟨p,yes⟩,.refl⟩⟩

theorem gaps_nonempty_of_one (p : Pieces d) (one : Nat.card (Graph.Whole p)≤1) :
    ∃ b, Nonempty (Cap.Gaps p b) :=
  Cap.rectangle_reaches_gap p (rectangle_nonempty p one).some

#print axioms gaps_nonempty_of_one
#print axioms every_owner_at_site
#print axioms rectangle_nonempty
end RegularJordan.ActualSlots.HLevel
