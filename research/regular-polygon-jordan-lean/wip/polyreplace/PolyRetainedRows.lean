import RegularJordan.PolyPhysicalRows
import RegularJordan.PolyRetainedArc

/-! An actual row hitting a retained straight segment lies wholly in it. -/
noncomputable section
open Set CurvedDudeney CurvedDudeney.Alpha RegularPolygonJordan.Physical
namespace CurvedJ3.PolyReplace

structure Retainers {I : Type*} (P : I→Set Plane) where
  n : ℕ
  arc : Fin n→Arc
  straight : ∀ k,(arc k).IsStraight
  onRim : ∀ k, ∃ i,(arc k).carrier⊆frontier (P i)

namespace Retainers
variable {I : Type*} {P : I→Set Plane}

def kept (K : Retainers P) : Set Plane := ⋃ k,(K.arc k).carrier
def ends (K : Retainers P) : Set Plane := ⋃ k, {(K.arc k).start,(K.arc k).finish}

theorem ends_finite (K : Retainers P) : K.ends.Finite :=
  finite_iUnion fun _ => (finite_singleton _).insert _

theorem ends_kept (K : Retainers P) : K.ends⊆K.kept := by
  intro x hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx
  apply mem_iUnion.mpr
  refine ⟨k,?_⟩
  rcases hk with h|h
  · exact h.symm ▸ (arc_upstream (K.arc k)).left_mem
  · exact h.symm ▸ (arc_upstream (K.arc k)).right_mem

theorem straight_of_subarc (K : Retainers P) {k : Fin K.n} {a : Arc}
    (h : a.carrier⊆(K.arc k).carrier) : a.IsStraight := by
  have hc : Convex ℝ (K.arc k).carrier := by rw [K.straight]; exact convex_segment _ _
  have ha := arc_upstream a
  exact ha.eq_of_subset_arc (Schoenflies.isArcBetween_segment (arc_start_ne_finish a))
    (arc_upstream (K.arc k)) h (hc.segment_subset (h ha.left_mem) (h ha.right_mem))

theorem of_segment_family {F : Type*} [Finite F] (a b : F→Plane)
    (hn : ∀ f,a f≠b f) (ho : ∀ f,∃ i,segment ℝ (a f) (b f)⊆frontier (P i)) :
    ∃ K : Retainers P, K.kept=⋃ f,segment ℝ (a f) (b f) := by
  classical
  letI := Fintype.ofFinite F
  let u := Fintype.equivFin F
  choose A hA h0 h1 using fun f => arc_of_upstream (Schoenflies.isArcBetween_segment (hn f))
  let K : Retainers P :=
    { n := Fintype.card F
      arc := fun k => A (u.symm k)
      straight := by
        intro k
        change (A (u.symm k)).carrier=segment ℝ (A (u.symm k)).start (A (u.symm k)).finish
        rw [hA,h0,h1]
      onRim := by
        intro k
        obtain ⟨i,hi⟩ := ho (u.symm k)
        exact ⟨i,(hA _).symm ▸ hi⟩ }
  refine ⟨K,?_⟩
  ext x
  change (x∈⋃ k : Fin (Fintype.card F), (A (u.symm k)).carrier) ↔ _
  simp only [mem_iUnion,hA]
  constructor
  · rintro ⟨k,hk⟩; exact ⟨u.symm k,hk⟩
  · rintro ⟨f,hf⟩; exact ⟨u f,by simpa using hf⟩

end Retainers

theorem true_row_kept_or_open_free {X : Set Plane} {P : Fin 3→Set Plane} {V : Set Plane}
    (h : Partition X P) (T : TwoCuts X P) (R : OwnerRows P V) (K : Retainers P)
    (hV : (sites T : Set Plane)⊆V) (hKe : K.ends⊆V)
    (i : Fin 3) (e : Fin (R.n i)) :
    Disjoint (Beta.arcOpen (R.arc i e)) K.kept ∨
      ((R.arc i e).IsStraight ∧ (R.arc i e).carrier⊆K.kept) := by
  classical
  let a := R.arc i e
  by_cases hd : Disjoint (Beta.arcOpen a) K.kept
  · exact Or.inl hd
  · right
    obtain ⟨x,hx,hk⟩ := Set.not_disjoint_iff.mp hd
    obtain ⟨k,hm⟩ := mem_iUnion.mp hk
    obtain ⟨j,hj⟩ := K.onRim k
    have hai := full_neighbor_from_one_point h T (R.sub i e) ((R.avoids i e).mono_right hV)
      hx (hj hm)
    have hav : Disjoint (Beta.arcOpen a) {(K.arc k).start,(K.arc k).finish} :=
      (R.avoids i e).mono_right ((subset_iUnion (fun m => {(K.arc m).start,(K.arc m).finish}) k).trans hKe)
    have ho := absorb_retained_subarc
      (jordanCurve_iff_upstream.mp (jordanPieceTopology _ (h.jordan j)).2.2.2.2)
      (arc_upstream (K.arc k)) (arc_start_ne_finish _) hj (arc_upstream a).isPreconnected_diff
      (sdiff_subset.trans hai) hav hx hm
    have hc : a.carrier⊆(K.arc k).carrier :=
      (arc_upstream a).closure_diff_eq ▸ closure_minimal ho (arc_upstream _).isArc.isClosed
    exact ⟨K.straight_of_subarc hc,hc.trans (subset_iUnion (fun m : Fin K.n => (K.arc m).carrier) k)⟩

theorem true_row_type {X : Set Plane} {P : Fin 3→Set Plane} {V : Set Plane}
    (h : Partition X P) (T : TwoCuts X P) (R : OwnerRows P V) (K : Retainers P)
    (hV : (sites T : Set Plane)⊆V) (he : K.ends⊆V) (hRim : frontier X ⊆ K.kept)
    (i : Fin 3) (e : Fin (R.n i)) :
    ((R.arc i e).IsStraight ∧ (R.arc i e).carrier⊆frontier X) ∨
      (Beta.arcOpen (R.arc i e)⊆interior X ∧ ∃ j≠i,(R.arc i e).carrier⊆frontier (P j)) := by
  let a := R.arc i e
  have hd : Disjoint (Beta.arcOpen a) (sites T) := (R.avoids i e).mono_right hV
  obtain ⟨n,hn,hsub⟩ := continuous_edge_neighbor h T i (R.arc i e) (R.sub i e) hd
  cases n with
  | none =>
    left
    refine ⟨?_,hsub⟩
    rcases true_row_kept_or_open_free h T R K hV he i e with hfree | hs
    · obtain ⟨x,hx⟩ := (arc_upstream a).isConnected_diff.nonempty
      exact (Set.disjoint_left.mp hfree hx (hRim (hsub hx.1))).elim
    · exact hs.1
  | some j =>
    right
    refine ⟨?_,j,by simpa using hn,hsub⟩
    intro x hx
    by_contra hint
    have hp := (R.sub i e) hx.1
    have hH : x∈X := h.subset_host i ((h.closed i).frontier_subset hp)
    have hX : x∈frontier X := ⟨subset_closure hH,hint⟩
    have hu := unique_neighbor h T hp (fun hm => Set.disjoint_left.mp hd hx hm)
    have heq : (none : Option (Fin 3))=some j := hu.unique ⟨by simp,hX⟩ ⟨hn,hsub hx.1⟩
    cases heq

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.true_row_kept_or_open_free
#print axioms CurvedJ3.PolyReplace.true_row_type
