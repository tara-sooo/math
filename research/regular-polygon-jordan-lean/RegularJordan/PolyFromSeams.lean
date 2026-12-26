import RegularJordan.PolyGuardedEdges
import Schoenflies.RealizeSubdiv

/-! Fill the true redrawn owner cycles to obtain the two exact covers. -/
noncomputable section
open Set CurvedDudeney CurvedDudeney.Alpha
namespace CurvedJ3.PolyReplace
variable {I E : Type*} {H : Bool→Set Plane} {P : Bool→I→Set Plane} {A : E→Arc} {tag : E→Bool}

theorem GuardedEdges.verify_host [Finite I] [Nonempty I] [Finite E] {d : FiniteSeams H P A tag}
    (b : GuardedEdges d) (hH : ∀ t, IsJordanPiece (H t)) (hconv : ∀ t, Convex ℝ (H t))
    (hp : ∀ t i, IsJordanPiece (P t i))
    (hd : ∀ t, Pairwise fun i j => Disjoint (interior (P t i)) (interior (P t j))) (t : Bool) :
    VerifiedHost (H t) (ownerCycle d.own tag b.edge t) := by
  classical
  let C := ownerCycle d.own tag b.edge t
  let F := {e : E // tag e=t}
  let G := ⋃ f : F, b.edge f.val
  have hC (i : I) : IsJordanCurve (C i) :=
    d.new_cycles_jordan b.edge b.arc b.cross hp t i
  have hneq : Pairwise fun i j => C i≠C j := d.new_cycles_distinct b.edge b.split.mark
    (marker_in_cycle_iff d.own tag A b.edge b.split.mark b.marker b.cross) t
    (distinct_old_rims (P t) (hp t) (hd t))
  have hIn {e : E} (he : tag e=t) {i : I} (ho : d.own i e) : b.edge e ⊆ C i :=
    fun _ hx => mem_ownerCycle.mpr ⟨e,he,ho,hx⟩
  have hcycles : G=⋃ i,C i := by
    ext x
    constructor
    · intro hx
      obtain ⟨f,hf⟩ := mem_iUnion.mp hx
      obtain ⟨i,hi⟩ := d.owned f.val
      exact mem_iUnion.mpr ⟨i,hIn f.property hi hf⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨e,he,_,hm⟩ := mem_ownerCycle.mp hi
      exact mem_iUnion.mpr ⟨⟨e,he⟩,hm⟩
  have hsub : G⊆H t := by
    intro x hx
    obtain ⟨f,hf⟩ := mem_iUnion.mp hx
    exact f.property ▸ (b.host f.val hf)
  choose l r hl using b.poly
  let L (p : F×Bool) := if p.2 then r p.1.val else l p.1.val
  have hpoly : G=⋃ p, Schoenflies.poly (L p) := by
    ext x
    constructor
    · intro hx
      obtain ⟨f,hf⟩ := mem_iUnion.mp hx
      rcases (hl f.val ▸ hf : x∈Schoenflies.poly (l f.val) ∪ Schoenflies.poly (r f.val)) with h|h
      · exact mem_iUnion.mpr ⟨(f,false),h⟩
      · exact mem_iUnion.mpr ⟨(f,true),h⟩
    · intro hx
      obtain ⟨⟨f,side⟩,hf⟩ := mem_iUnion.mp hx
      apply mem_iUnion.mpr
      refine ⟨f,?_⟩
      rw [hl f.val]
      cases side
      · exact Or.inl hf
      · exact Or.inr hf
  let O (f : F) := b.edge f.val \ {(A f.val).start,(A f.val).finish}
  have hO : G=⋃ e, closure (O e) := by
    apply iUnion_congr
    intro e
    exact (b.arc e.val).closure_diff_eq.symm
  have hocc : ∀ x∈G,x∈interior (H t) → x∉(∅ : Set Plane) → ∃ i j,i≠j ∧ x∈C i ∧ x∈C j := by
    intro x hx hint _
    obtain ⟨e,he⟩ := mem_iUnion.mp hx
    rcases d.kind e.val with hr|⟨_,i,j,hij,hi,hj⟩
    · have hfr := hr.2 (b.freeze e.val hr.1 ▸ he : x∈(A e.val).carrier)
      exact (hfr.2 (e.property.symm ▸ hint)).elim
    · exact ⟨i,j,hij,hIn e.property hi he,hIn e.property hj he⟩
  have htest : ∀ i f, O f ⊆ C i ∨ (Disjoint (O f) (C i) ∧
      ∃ w∈O f, ∃ K : Set Plane, IsPreconnected K ∧ w∈K ∧ (∃ z∈K,z∉H t) ∧ Disjoint K (C i)) := by
    intro i f
    by_cases ho : d.own i f.val
    · exact Or.inl (sdiff_subset.trans (hIn f.property ho))
    · right
      constructor
      · apply Set.disjoint_left.mpr
        intro x hx hc
        obtain ⟨j,ht,hj,hm⟩ := mem_ownerCycle.mp hc
        have hn : f.val≠j := fun he => ho (he.symm ▸ hj)
        exact hx.2 (b.cross f.val j hn (f.property.trans ht.symm) _ hx.1 hm).1
      · obtain ⟨K,hk,hm,⟨z,hz,hfar⟩,hd'⟩ := b.guard i f.val ho
        exact ⟨b.split.mark f.val,b.marker f.val,K,hk,hm,
          ⟨z,hz,f.property ▸ hfar⟩,
          Eq.mp (congrArg (fun u => Disjoint K (ownerCycle d.own tag b.edge u i)) f.property) hd'⟩
  have ht := jordanPieceTopology _ (hH t)
  obtain ⟨cover,disj⟩ := exact_host_of_physical_edges (H t) (hconv t) ht.1 ht.2.1
    (hH t) C hC hneq L G hpoly hcycles hsub ∅ finite_empty hocc O hO
    (fun e => (b.arc e.val).isPreconnected_diff) htest
  refine ⟨hC,cover,disj,?_⟩
  intro i
  apply finiteSegments_of_polylines L
  rw [← hpoly,hcycles]
  exact subset_iUnion _ i

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.GuardedEdges.verify_host
