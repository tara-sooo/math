import Schoenflies.TwoArcs
import Schoenflies.Subarc
import Mathlib.Topology.Connected.Clopen

/-! A real uncut owner circle contains a return arc avoiding the open
part of any prescribed named horizontal edge on it. No combinatorial
enumeration of the circle and no ambient surface classification are
assumed. -/
set_option autoImplicit false
namespace RegularJordan.CircleBypass
open Schoenflies Set

theorem alternative {C A : Set Plane} {p q : Plane} (curve : IsJordanCurve C)
    (proper : p≠q) (arc : IsArcBetween A p q) (sub : A⊆C) :
    ∃ B : Set Plane, IsArcBetween B p q ∧ B⊆C ∧
      ∀ x∈B,x∈A → x=p ∨ x=q := by
  obtain ⟨D,F,hD,hF,hu,hd⟩ := curve.two_arcs (sub arc.left_mem) (sub arc.right_mem) proper
  let K := A \ {p,q}
  have hK : IsPreconnected K := arc.isPreconnected_diff
  have hu' : K⊆D∪F := fun _ hx => hu ▸ sub hx.1
  have he : K ∩ (D∩F)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hm⟩
    exact hx.2 (hd ▸ hm)
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hK) _ _ hD.isArc.isClosed
      hF.isArc.isClosed hu' he with h|h
  · refine ⟨F,hF,hu ▸ subset_union_right,?_⟩
    intro x hF' hA
    by_contra! no
    have hm : x∉({p,q}:Set Plane) := by simpa using no
    exact hm (hd ▸ (show x∈D∩F from ⟨h ⟨hA,hm⟩,hF'⟩))
  · refine ⟨D,hD,hu ▸ subset_union_left,?_⟩
    intro x hD' hA
    by_contra! no
    have hm : x∉({p,q}:Set Plane) := by simpa using no
    exact hm (hd ▸ (show x∈D∩F from ⟨hD',h ⟨hA,hm⟩⟩))

#print axioms alternative
end RegularJordan.CircleBypass
