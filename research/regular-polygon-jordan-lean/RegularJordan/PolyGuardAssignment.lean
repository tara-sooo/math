import RegularJordan.PolyGuard

/-!
# Assign the finitely many escape guards to all redrawable edge tubes

All compact guards are constructed in the *old* disk exteriors. A
boundary edge of one owner receives the complement of each guard for
that owner. Finite intersections give open sets containing the old
edge, so the simultaneous-redrawing theorem applies. This proves the
new boundary avoids each required compact guard; it does not presume
any information about the new filled disk's interior.
-/
noncomputable section
open Set CurvedDudeney CurvedDudeney.Alpha
namespace CurvedJ3.PolyReplace

/-- Edges may be subdivided, and tests may be on different (coarser)
physical edges. `owner` and `test` are relations so that only same-tag
housekeeping is required when the two embeddings overlap in the plane. -/
theorem allocate_escape_tubes {I E T : Type*} [Finite I] [Finite T]
    (P : I→Set Plane) (hp : ∀ i, IsJordanPiece (P i)) (old : E→Set Plane)
    (owner : I→E→Prop) (test : I→T→Prop) (mark : T→Plane) (far : I→Plane)
    (hown : ∀ i e, owner i e → old e ⊆ P i) (hmark : ∀ i t, test i t → mark t ∉ P i)
    (hfar : ∀ i, far i ∉ P i) :
    ∃ K : I→T→Set Plane, ∃ U : E→Set Plane,
      (∀ i t, test i t → IsCompact (K i t) ∧ IsPreconnected (K i t) ∧
        mark t ∈ K i t ∧ far i ∈ K i t ∧ Disjoint (K i t) (P i)) ∧
      (∀ e, IsOpen (U e) ∧ old e ⊆ U e) ∧
      (∀ i t e, test i t → owner i e → Disjoint (K i t) (U e)) := by
  classical
  have ex (i : I) (t : T) : ∃ k : Set Plane, IsCompact k ∧
      (test i t → IsPreconnected k ∧ mark t∈k ∧ far i∈k ∧ Disjoint k (P i)) := by
    by_cases htest : test i t
    · obtain ⟨k,hk,hconn,hm,hf,hd⟩ := compact_exterior_guard (hp i) (hmark i t htest) (hfar i)
      exact ⟨k,hk,fun _ => ⟨hconn,hm,hf,hd⟩⟩
    · exact ⟨∅,isCompact_empty,fun h => (htest h).elim⟩
  choose k hk hdata using ex
  let U (e : E) := ⋂ z : {z : I × T // owner z.1 e ∧ test z.1 z.2}, (k z.val.1 z.val.2)ᶜ
  refine ⟨k,U,fun i t ht => ⟨hk i t,hdata i t ht⟩,?_,?_⟩
  · intro e
    refine ⟨isOpen_iInter_of_finite (fun z => (hk z.val.1 z.val.2).isClosed.isOpen_compl),?_⟩
    intro x hx
    apply mem_iInter.mpr
    intro z hz
    exact Set.disjoint_left.mp (hdata _ _ z.property.2).2.2.2 hz
      (hown z.val.1 e z.property.1 hx)
  · intro i t e ht ho
    exact Set.disjoint_left.mpr fun _ hk' hu =>
      mem_iInter.mp hu ⟨(i,t),ho,ht⟩ hk'

/-- Every part of a new owner's cycle, not just one selected occurrence,
avoids the corresponding guard when its edges were drawn in these tubes. -/
theorem guard_avoids_new_cycle {I E T : Type*} (K : I→T→Set Plane) (U B : E→Set Plane)
    (owner : I→E→Prop) (test : I→T→Prop) (C : I→Set Plane)
    (hfit : ∀ e, B e ⊆ U e)
    (hsep : ∀ i t e, test i t → owner i e → Disjoint (K i t) (U e))
    (hcycle : ∀ i x, x∈C i → ∃ e, owner i e ∧ x∈B e) :
    ∀ i t, test i t → Disjoint (K i t) (C i) := by
  intro i t ht
  apply Set.disjoint_left.mpr
  intro x hk hc
  obtain ⟨e,ho,hx⟩ := hcycle _ _ hc
  exact Set.disjoint_left.mp (hsep i t e ht ho) hk (hfit e hx)

/-- For finitely many closed old disks with disjoint interiors, a
fixed marker on a nonincident physical edge cannot lie in that closed
disk. Its owning old disk has regular-closed interior, so even its
boundary cannot enter another disk's interior. -/
theorem nonincident_marker_outside {I : Type*} (P : I→Set Plane)
    (hp : ∀ i, IsJordanPiece (P i))
    (hd : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))) {i j : I}
    (hne : i≠j) {w : Plane} (hw : w∈P j) (hn : w∉frontier (P i)) : w∉P i := by
  intro hwi
  have hxi : w ∈ interior (P i) := by
    by_contra h'
    exact hn ⟨subset_closure hwi,h'⟩
  have hclosed : P j ⊆ (interior (P i))ᶜ := by
    rw [← (jordanPieceTopology _ (hp j)).2.2.2.1]
    exact closure_minimal (fun _ hj hi => (Set.disjoint_left.mp (hd hne)) hi hj)
      isOpen_interior.isClosed_compl
  exact hclosed hw hxi

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.allocate_escape_tubes
#print axioms CurvedJ3.PolyReplace.nonincident_marker_outside
