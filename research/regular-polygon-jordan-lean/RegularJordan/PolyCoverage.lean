import CurvedJ3.DenseCover
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Exact coverage from retained points and the two local sides of an edge

This alternative does not assume a face-count formula, an orientation of
the new cycles, winding-number additivity, or a rotation system. A
retained interior marker of each physical open edge tests all disks not
owning that edge. Connectedness propagates its exterior membership
along the whole open edge. Each new disk interior is then disjoint from
the *entire* graph and is a complementary component. At a nonvertex of
an interior straight edge, the two preconnected local sides must be
occupied by the two owners, so no uncovered host component is possible.
-/
noncomputable section
open Set
namespace CurvedJ3.PolyReplace

/-- On a connected set disjoint from a set's boundary, its interior
membership is constant. -/
theorem interior_all_or_none {X : Type*} [TopologicalSpace X] {A C : Set X}
    (hC : IsPreconnected C) (hdis : Disjoint C (frontier A)) :
    C ⊆ interior A ∨ C ⊆ (closure A)ᶜ := by
  apply hC.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
  · exact Set.disjoint_left.mpr fun _ hi ho => ho (subset_closure (interior_subset hi))
  · intro x hx
    by_cases hi : x ∈ interior A
    · exact Or.inl hi
    · exact Or.inr fun ho => Set.disjoint_left.mp hdis hx ⟨ho,hi⟩

/-- The marked open edges already certify that no point of the full
closed physical graph lies in the new disk interior. Edges actually on
the circle need no witness. The chosen marker of every other open edge
may be shared among all the different disk tests. -/
theorem marked_graph_avoids_interior {X E : Type*} [TopologicalSpace X]
    (edge : E → Set X) (A : Set X) (hconn : ∀ e, IsPreconnected (edge e))
    (hm : ∀ e, edge e ⊆ frontier A ∨
      (Disjoint (edge e) (frontier A) ∧ ∃ w ∈ edge e, w ∉ interior A)) :
    Disjoint (⋃ e, closure (edge e)) (interior A) := by
  apply Set.disjoint_left.mpr
  rintro x hx hxi
  obtain ⟨e,he⟩ := mem_iUnion.mp hx
  have hsub : edge e ⊆ (interior A)ᶜ := by
    rcases hm e with h | ⟨hd,w,hw,hw'⟩
    · exact fun _ hy hiy => (h hy).2 hiy
    · rcases interior_all_or_none (hconn e) hd with hi | ho
      · exact (hw' (hi hw)).elim
      · exact fun _ hy hiy => ho hy (subset_closure (interior_subset hiy))
  exact (closure_minimal hsub isOpen_interior.isClosed_compl he) hxi

/-- Each connected disk interior avoiding the graph is a whole actual
complementary component, not a smaller cell. -/
theorem interior_is_graph_component {X : Type*} [TopologicalSpace X] {G A : Set X}
    (hF : frontier A ⊆ G) (havoid : Disjoint G (interior A))
    (hconn : IsPreconnected (interior A)) {x : X} (hx : x ∈ interior A) :
    connectedComponentIn Gᶜ x = interior A := by
  have hsub : interior A ⊆ Gᶜ := fun _ hi hg => Set.disjoint_left.mp havoid hg hi
  have hinc := hconn.subset_connectedComponentIn hx hsub
  apply Subset.antisymm _ hinc
  have hdis : Disjoint (connectedComponentIn Gᶜ x) (frontier A) :=
    Set.disjoint_left.mpr fun _ hz hf => (connectedComponentIn_subset Gᶜ x hz) (hF hf)
  rcases interior_all_or_none (isPreconnected_connectedComponentIn) hdis with h | h
  · exact h
  · exact ((h (hinc hx)) (subset_closure (interior_subset hx))).elim

/-- Pairwise interior disjointness follows from only one retained
owner-exclusive point in each new disk. -/
theorem marked_interiors_disjoint {X I : Type*} [TopologicalSpace X]
    (G : Set X) (P : I → Set X) (hF : ∀ i, frontier (P i) ⊆ G)
    (ha : ∀ i, Disjoint G (interior (P i))) (hc : ∀ i, IsPreconnected (interior (P i)))
    (w : I → X) (hw : ∀ i, w i ∈ interior (P i))
    (hx : ∀ i j, i ≠ j → w i ∉ interior (P j)) :
    Pairwise fun i j => Disjoint (interior (P i)) (interior (P j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have h1 := interior_is_graph_component (hF i) (ha i) (hc i) hxi
  have h2 := interior_is_graph_component (hF j) (ha j) (hc j) hxj
  exact hx i j hij ((h1.symm.trans h2) ▸ hw i)

/-- A boundary of the fixed host is also part of the graph, so an
interior witness in the host proves every point of that piece stays in
the closed host. -/
theorem marked_pieces_stay_in_host {X I : Type*} [TopologicalSpace X]
    (G H : Set X) (P : I → Set X) (hF : frontier H ⊆ G)
    (ha : ∀ i, Disjoint G (interior (P i))) (hc : ∀ i, IsPreconnected (interior (P i)))
    (hP : ∀ i, closure (interior (P i)) = P i) (hH : IsClosed H)
    (w : I → X) (hw : ∀ i, w i ∈ interior (P i) ∧ w i ∈ interior H) :
    ∀ i, P i ⊆ H := by
  intro i
  have hdis : Disjoint (interior (P i)) (frontier H) := (ha i).symm.mono_right hF
  rcases interior_all_or_none (hc i) hdis with h | h
  · rw [← hP i]
    exact closure_minimal (h.trans interior_subset) hH
  · exact ((h (hw i).1) (subset_closure (interior_subset (hw i).2))).elim

/-- A straight open edge is covered on both sides by its given pair of
boundary owners. Only connectedness and avoiding the graph are used
for the two banks; there is no input stating which owner has which bank. -/
theorem cover_near_two_sided_edge {X I : Type*} [TopologicalSpace X] [Finite I]
    (G : Set X) (P : I → Set X) (hP : ∀ i, closure (interior (P i)) = P i)
    (hF : ∀ i, frontier (P i) ⊆ G) (ha : ∀ i, Disjoint G (interior (P i)))
    (hd : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j)))
    (hD : Dense Gᶜ) {i j : I} (hij : i≠j) {x : X} (hx : x ∈ P i) (hx' : x ∈ P j)
    {U L R : Set X} (hU : IsOpen U) (hm : x ∈ U)
    (hL : IsPreconnected L) (hR : IsPreconnected R)
    (hl : L ⊆ Gᶜ) (hr : R ⊆ Gᶜ) (hLR : U ∩ Gᶜ ⊆ L ∪ R) :
    U ⊆ ⋃ k, P k := by
  have owner {c : I} (hc : x ∈ P c) :
      (L.Nonempty ∧ L ⊆ interior (P c)) ∨ (R.Nonempty ∧ R ⊆ interior (P c)) := by
    have hmem : x ∈ closure (interior (P c)) := by rwa [hP c]
    obtain ⟨y,hy,hi⟩ := mem_closure_iff.mp hmem U hU hm
    have hgy : y ∈ Gᶜ := fun hg => Set.disjoint_left.mp (ha c) hg hi
    have side {B : Set X} (hb : y ∈ B) (hB : IsPreconnected B) (hb' : B ⊆ Gᶜ) :
        B.Nonempty ∧ B ⊆ interior (P c) := by
      have hdis : Disjoint B (frontier (P c)) :=
        Set.disjoint_left.mpr fun _ hz hf => hb' hz (hF c hf)
      rcases interior_all_or_none hB hdis with h | h
      · exact ⟨⟨_,hb⟩,h⟩
      · exact ((h hb) (subset_closure (interior_subset hi))).elim
    rcases hLR ⟨hy,hgy⟩ with h | h
    · exact Or.inl (side h hL hl)
    · exact Or.inr (side h hR hr)
  have f (B : Set X) (hB : B.Nonempty) (a : B ⊆ interior (P i)) (b : B ⊆ interior (P j)) :
      False := by obtain ⟨t,ht⟩ := hB; exact Set.disjoint_left.mp (hd hij) (a ht) (b ht)
  have hcover : L ∪ R ⊆ ⋃ k, P k := by
    rcases owner hx with ⟨ne,a⟩ | ⟨ne,a⟩ <;> rcases owner hx' with ⟨_,b⟩ | ⟨_,b⟩
    · exact (f _ ne a b).elim
    · exact union_subset (fun y hy => mem_iUnion.mpr ⟨i,interior_subset (a hy)⟩)
        (fun y hy => mem_iUnion.mpr ⟨j,interior_subset (b hy)⟩)
    · exact union_subset (fun y hy => mem_iUnion.mpr ⟨j,interior_subset (b hy)⟩)
        (fun y hy => mem_iUnion.mpr ⟨i,interior_subset (a hy)⟩)
    · exact (f _ ne a b).elim
  exact (hD.open_subset_closure_inter hU).trans (closure_minimal (hLR.trans hcover)
    (isClosed_iUnion_of_finite fun k => hP k ▸ isClosed_closure))

/-- Exact closed coverage using only the connected punctured host,
its density, and ordinary neighborhoods of the *nonvertex* interior
edges. No global count of complement components appears. -/
theorem exact_cover_from_nonvertex_neighborhoods {X I : Type*} [TopologicalSpace X] [Finite I]
    (H G V : Set X) (P : I → Set X) (hp : ∀ i, IsClosed (P i))
    (hcontained : ∀ i, P i ⊆ H) (hfront : ∀ i, frontier (P i) ⊆ G)
    (hdense : H ⊆ closure (interior H \ V)) (hconn : IsPreconnected (interior H \ V))
    (hne : ∃ x ∈ interior H \ V, x ∈ ⋃ i, P i)
    (hlocal : ∀ x ∈ interior H \ V, x ∈ G → x ∈ interior (⋃ i, P i)) :
    (⋃ i, P i) = H := by
  let T := ⋃ i, P i
  have hclosed : IsClosed T := isClosed_iUnion_of_finite hp
  have hno : Disjoint (interior H \ V) (frontier T) := by
    apply Set.disjoint_left.mpr
    intro x hx hF
    have hmem : x ∈ T := hclosed.closure_eq ▸ hF.1
    by_cases hg : x ∈ G
    · exact hF.2 (hlocal x hx hg)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
      have hin : x ∈ interior (P i) := by
        by_contra ho
        exact hg (hfront i ⟨subset_closure hi,ho⟩)
      exact hF.2 (interior_mono (subset_iUnion P i) hin)
  rcases interior_all_or_none hconn hno with hin | hout
  · exact Subset.antisymm (iUnion_subset hcontained) (hdense.trans
      (closure_minimal (hin.trans interior_subset) hclosed))
  · obtain ⟨x,hx,hy⟩ := hne
    exact ((hout hx) (subset_closure hy)).elim

end CurvedJ3.PolyReplace

#print axioms CurvedJ3.PolyReplace.marked_graph_avoids_interior
#print axioms CurvedJ3.PolyReplace.marked_interiors_disjoint
#print axioms CurvedJ3.PolyReplace.cover_near_two_sided_edge
#print axioms CurvedJ3.PolyReplace.exact_cover_from_nonvertex_neighborhoods
