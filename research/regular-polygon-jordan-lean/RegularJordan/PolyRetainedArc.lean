import Schoenflies.TwoArcs
import Schoenflies.MatchedArc

/-!
# A live arc cannot enter a retained closed subarc without touching its ends

Purely geometric, with no tangents, differentiability or linear length.
Applied to a retained straight segment lying on the same actual old
Jordan rim, this separates retained straight rows from open residual rows.
-/
noncomputable section
open Set Schoenflies
namespace CurvedJ3.PolyReplace

theorem retained_closure_open {A : Set Plane} {p q : Plane} (h : IsArcBetween A p q) :
    closure (A \ {p,q})=A := by
  apply Subset.antisymm (closure_minimal sdiff_subset h.isArc.isClosed)
  intro x hx
  by_cases hp : x=p
  · exact hp.symm ▸ h.left_mem_closure_diff
  by_cases hq : x=q
  · exact hq.symm ▸ h.right_mem_closure_diff
  exact subset_closure ⟨hx,fun he => he.elim hp hq⟩

theorem avoid_closed_join {X : Type*} [TopologicalSpace X] {L R Q : Set X}
    (hl : IsClosed L) (hr : IsClosed R) (hq : IsPreconnected Q) (hs : Q⊆L∪R)
    (hd : Disjoint Q (L∩R)) {x : X} (hx : x∈Q) (hxl : x∈L) : Q⊆L := by
  intro y hy
  by_contra hn
  obtain ⟨z,hz,h1,h2⟩ := isPreconnected_closed_iff.mp hq L R hl hr hs
    ⟨x,hx,hxl⟩ ⟨y,hy,(hs hy).resolve_left hn⟩
  exact Set.disjoint_left.mp hd hz ⟨h1,h2⟩

theorem absorb_retained_subarc {C A Q : Set Plane} {p q x : Plane} (hC : IsJordanCurve C)
    (hA : IsArcBetween A p q) (hpq : p≠q) (hsub : A⊆C)
    (hQ : IsPreconnected Q) (hQC : Q⊆C) (hav : Disjoint Q {p,q}) (hx : x∈Q) (ha : x∈A) :
    Q⊆A := by
  obtain ⟨L,R,hL,hR,hUnion,hInter⟩ := hC.two_arcs (hsub hA.left_mem) (hsub hA.right_mem) hpq
  let M : Set Plane := {p,q}
  have core (K D : Set Plane) (hK : IsArcBetween K p q) (hD : IsArcBetween D p q)
      (hu : K∪D=C) (hd : K∩D=M) (w : Plane) (hw : w∈A \ M) (haK : w∈K) : Q⊆A := by
    have hsubK := avoid_closed_join hK.isArc.isClosed hD.isArc.isClosed hA.isPreconnected_diff
      (fun _ hy => hu.symm ▸ hsub hy.1)
      (Set.disjoint_left.mpr (fun _ hy hm => hy.2 (hd ▸ hm : _ ∈ M))) hw haK
    have hAK : A⊆K := (retained_closure_open hA) ▸ closure_minimal hsubK hK.isArc.isClosed
    have he := hA.eq_of_subset_arc hK hK hAK subset_rfl
    rw [he]
    exact avoid_closed_join hK.isArc.isClosed hD.isArc.isClosed hQ (hu.symm ▸ hQC)
      (hd.symm ▸ hav) hx (he ▸ ha)
  obtain ⟨w,hw⟩ := hA.isConnected_diff.nonempty
  rcases hUnion.ge (hsub hw.1) with hl|hr
  · exact core L R hL hR hUnion hInter w hw hl
  · exact core R L hR hL ((union_comm R L).trans hUnion) ((inter_comm R L).trans hInter) w hw hr

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.absorb_retained_subarc
