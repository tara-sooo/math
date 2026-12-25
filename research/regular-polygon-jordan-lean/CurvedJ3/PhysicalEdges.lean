import Physical
import CurvedDudeney.Delta.RoundTwoBoundary

/-!
# Physical edge carriers for arbitrary three-cell Jordan partitions

We extract the finite set of actual multisites and give every compact edge
a partner: another real material, or the host exterior. The partner is
constant over the open edge and its frontier contains the closed edge.
The input consists solely of the original geometric partition.
-/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Physical
open CurvedDudeney Set
open scoped Classical

variable {X : Set Plane} {P : Fin 3 → Set Plane}

/-- The original degree-at-least-three sites, including contacts with the
exterior disk but excluding artificial subdivision points. -/
def sites (T : TwoCuts X P) : Finset Plane := rimSites T ∪ innerSites T

theorem two_le_owners {x : Plane} {i j : Fin 3} (hij : i ≠ j)
    (hi : x ∈ P i) (hj : x ∈ P j) : 2 ≤ (owners P x).card := by
  have hs : ({i,j} : Finset (Fin 3)) ⊆ owners P x := by
    intro l hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact mem_owners.mpr hi
    · exact mem_owners.mpr hj
  simpa only [Finset.card_pair hij] using Finset.card_le_card hs

theorem three_owners {x : Plane} {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) (hi : x ∈ P i) (hj : x ∈ P j) (hl : x ∈ P l) :
    (owners P x).card = 3 := by
  have ha : ∀ m : Fin 3, m = i ∨ m = j ∨ m = l :=
    (by decide : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
      ∀ m : Fin 3, m = i ∨ m = j ∨ m = l) i j l hij hil hjl
  have hu : owners P x = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro m
    rw [mem_owners]
    rcases ha m with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hl
  simp [hu]

theorem firstEndpoint_contact (T : TwoCuts X P) {x : Plane}
    (hx : x ∈ Alpha.firstEndpoints T) :
    x ∈ P (T.labels 2) ∧ (x ∈ P (T.labels 0) ∨ x ∈ P (T.labels 1)) := by
  have hF := (Alpha.first_cut_frontier_iff T (Alpha.firstEndpoints_frontier T hx)).mpr hx
  have he := (Alpha.twoCuts_intersections T).1.ge hF
  exact ⟨he.2,he.1⟩

theorem firstEndpoint_site (h : Partition X P) (T : TwoCuts X P) {x : Plane}
    (hx : x ∈ Alpha.firstEndpoints T) :
    x ∈ sites T ∧ x ∈ frontier (P (T.labels 2)) := by
  obtain ⟨h2,h0|h1⟩ := firstEndpoint_contact T hx
  · have hn : T.labels 2 ≠ T.labels 0 := T.labels.injective.ne (by decide)
    exact ⟨Finset.mem_union_left _ ((mem_rimSites h T x).mpr
      ⟨Alpha.firstEndpoints_frontier T hx,two_le_owners hn h2 h0⟩), h.common_frontier hn h2 h0⟩
  · have hn : T.labels 2 ≠ T.labels 1 := T.labels.injective.ne (by decide)
    exact ⟨Finset.mem_union_left _ ((mem_rimSites h T x).mpr
      ⟨Alpha.firstEndpoints_frontier T hx,two_le_owners hn h2 h1⟩), h.common_frontier hn h2 h1⟩

theorem secondEndpoint_site (h : Partition X P) (T : TwoCuts X P) {x : Plane}
    (hx : x ∈ Alpha.secondEndpoints T) :
    x ∈ sites T ∧ x ∈ frontier (P (T.labels 0)) ∧ x ∈ frontier (P (T.labels 1)) := by
  have he := (Alpha.twoCuts_intersections T).2.ge (second_endpoint_mem_cut T hx)
  have hn : T.labels 0 ≠ T.labels 1 := T.labels.injective.ne (by decide)
  refine ⟨?_,h.common_frontier hn he.1 he.2,h.common_frontier hn.symm he.2 he.1⟩
  by_cases hI : x ∈ interior X
  · exact Finset.mem_union_right _ ((mem_innerSites h T x).mpr
      ⟨hI,(interior_triple_iff h T hI).mpr hx⟩)
  · have hB : x ∈ frontier X := by
      rw [h.closed_host.frontier_eq]
      exact ⟨Alpha.secondEndpoints_subset T hx,hI⟩
    exact Finset.mem_union_left _ ((mem_rimSites h T x).mpr ⟨hB,two_le_owners hn he.1 he.2⟩)

/-- There are already two *true* sites on every material circle, so no
generic anchors have to be charged to the return budget. -/
theorem two_anchors (h : Partition X P) (T : TwoCuts X P) (i : Fin 3) :
    ∃ p ∈ sites T, ∃ q ∈ sites T, p ∈ frontier (P i) ∧ q ∈ frontier (P i) ∧ p ≠ q := by
  have hS := Finset.one_lt_card.mp (show 1 < (Alpha.secondEndpoints T).card by
    rw [Alpha.secondEndpoints_card]; decide)
  have hF := Finset.one_lt_card.mp (show 1 < (Alpha.firstEndpoints T).card by
    rw [Alpha.firstEndpoints_card]; decide)
  obtain ⟨p,hp,q,hq,hpq⟩ := hS
  obtain ⟨u,hu,v,hv,huv⟩ := hF
  obtain ⟨j,rfl⟩ := T.labels.surjective i
  fin_cases j
  · exact ⟨p,(secondEndpoint_site h T hp).1,q,(secondEndpoint_site h T hq).1,
      (secondEndpoint_site h T hp).2.1,(secondEndpoint_site h T hq).2.1,hpq⟩
  · exact ⟨p,(secondEndpoint_site h T hp).1,q,(secondEndpoint_site h T hq).1,
      (secondEndpoint_site h T hp).2.2,(secondEndpoint_site h T hq).2.2,hpq⟩
  · exact ⟨u,(firstEndpoint_site h T hu).1,v,(firstEndpoint_site h T hv).1,
      (firstEndpoint_site h T hu).2,(firstEndpoint_site h T hv).2,huv⟩

/-- The frontier of a possible opposite cell. The exterior term is literally
the host frontier, not an extra material. -/
def neighborBoundary (X : Set Plane) (P : Fin 3 → Set Plane) : Option (Fin 3) → Set Plane
  | none => frontier X
  | some j => frontier (P j)

theorem neighborClosed (j : Option (Fin 3)) :
    IsClosed (neighborBoundary X P j) := by cases j <;> exact isClosed_frontier

/-- Every internal boundary point has a genuine second owner. This uses
finite closed coverage, not any boundary measure. -/
theorem Partition.other_owner (h : Partition X P) {i : Fin 3} {x : Plane}
    (hb : x ∈ frontier (P i)) (hI : x ∈ interior X) : ∃ j ≠ i, x ∈ P j := by
  let O := interior X ∩ ⋂ j : {j : Fin 3 // j ≠ i}, (P j.1)ᶜ
  have hO : IsOpen O := isOpen_interior.inter
    (isOpen_iInter_of_finite fun j => (h.closed j.1).isOpen_compl)
  by_contra! hn
  have hx : x ∈ O := ⟨hI, mem_iInter.mpr fun j => hn j.1 j.2⟩
  have hs : O ⊆ P i := by
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (h.cover.ge (interior_subset hy.1))
    by_cases he : j = i
    · exact he ▸ hj
    · exact ((mem_iInter.mp hy.2 ⟨j,he⟩) hj).elim
  exact hb.2 (hO.subset_interior_iff.mpr hs hx)

/-- On an unmarked boundary point the neighboring cell is unique.
The unique cell may be the host exterior. -/
theorem unique_neighbor (h : Partition X P) (T : TwoCuts X P)
    {i : Fin 3} {x : Plane} (hb : x ∈ frontier (P i)) (hn : x ∉ sites T) :
    ∃! j : Option (Fin 3), j ≠ some i ∧ x ∈ neighborBoundary X P j := by
  have hx := (h.closed i).closure_eq.le (frontier_subset_closure hb)
  have hxX := h.subset_host i hx
  by_cases hI : x ∈ interior X
  · obtain ⟨j,hji,hj⟩ := h.other_owner hb hI
    refine ⟨some j,⟨by simpa, h.common_frontier hji hj hx⟩,?_⟩
    rintro (_ | l) ⟨hl,hf⟩
    · exact (hf.2 hI).elim
    · have hli : l ≠ i := by simpa using hl
      have hxl := (h.closed l).closure_eq.le (frontier_subset_closure hf)
      by_contra he
      have hlj : l ≠ j := by simpa using he
      apply hn
      exact Finset.mem_union_right _ ((mem_innerSites h T x).mpr
        ⟨hI,three_owners hji.symm hli.symm hlj.symm hx hj hxl⟩)
  · have hB : x ∈ frontier X := by rw [h.closed_host.frontier_eq]; exact ⟨hxX,hI⟩
    refine ⟨none,⟨by simp,hB⟩,?_⟩
    rintro (_ | l) ⟨hl,hf⟩
    · rfl
    · have hli : l ≠ i := by simpa using hl
      have hxl := (h.closed l).closure_eq.le (frontier_subset_closure hf)
      exact (hn (Finset.mem_union_left _ ((mem_rimSites h T x).mpr
        ⟨hB,two_le_owners hli hxl hx⟩))).elim

/-- Closed finite partitions of a connected set with unique pointwise
labels have a single label. This version keeps the actual equality witness. -/
theorem connected_unique_label {ι : Type*} [Finite ι] {C : ι → Set Plane} {A : Set Plane}
    (hA : IsConnected A) (hc : ∀ i, IsClosed (C i))
    (hu : ∀ x ∈ A, ∃! i, x ∈ C i) : ∃ i, A ⊆ C i := by
  obtain ⟨x,hx⟩ := hA.nonempty
  obtain ⟨i,hi,_⟩ := hu x hx
  let B := ⋃ j : {j : ι // j ≠ i}, C j.1
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j => hc j.1
  have hcov : A ⊆ C i ∪ B := by
    intro z hz
    obtain ⟨j,hj,_⟩ := hu z hz
    by_cases he : j = i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
  refine ⟨i,?_⟩
  intro y hy
  by_contra hn
  obtain ⟨z,hz,hzi,hzB⟩ := isPreconnected_closed_iff.mp hA.isPreconnected
    (C i) B (hc i) hB hcov ⟨x,hx,hi⟩ ⟨y,hy,(hcov hy).resolve_left hn⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hzB
  exact j.2 ((hu z hz).unique hj hzi)

theorem continuous_edge_neighbor (h : Partition X P) (T : TwoCuts X P) (i : Fin 3)
    (a : Arc) (hb : a.carrier ⊆ frontier (P i)) (hn : Disjoint (Beta.arcOpen a) (sites T)) :
    ∃ j : Option (Fin 3), j ≠ some i ∧ a.carrier ⊆ neighborBoundary X P j := by
  let J := {j : Option (Fin 3) // j ≠ some i}
  have hu (x : Plane) (hx : x ∈ Beta.arcOpen a) : ∃! j : J, x ∈ neighborBoundary X P j.1 := by
    obtain ⟨j,⟨hj,hb'⟩,huniq⟩ := unique_neighbor h T (hb hx.1)
      (fun hm => disjoint_left.mp hn hx hm)
    exact ⟨⟨j,hj⟩,hb',fun l hl => Subtype.ext (huniq l.1 ⟨l.2,hl⟩)⟩
  have ha := Alpha.arc_upstream a
  obtain ⟨j,hj⟩ := connected_unique_label ha.isConnected_diff
    (fun j : J => neighborClosed (X := X) (P := P) j.1) hu
  refine ⟨j.1,j.2,?_⟩
  have hcl := closure_minimal hj (neighborClosed j.1)
  have hsub : a.carrier ⊆ closure (Beta.arcOpen a) := by
    intro x hx
    by_cases he : x ∈ ({a.start,a.finish} : Set Plane)
    · rcases mem_insert_iff.mp he with rfl | he
      · exact ha.left_mem_closure_diff
      · rw [mem_singleton_iff] at he
        exact he ▸ ha.right_mem_closure_diff
    · exact subset_closure (show x ∈ Beta.arcOpen a from ⟨hx,he⟩)
  exact hsub.trans hcl

/-- Actual finite curves for one material, with true anchors. Extra specified
marks may include *all* host tips, and do not change the incidence budget. -/
theorem owned_curve_partition (h : Partition X P) (T : TwoCuts X P) (i : Fin 3)
    (extra : Finset Plane) :
    ∃ n : ℕ, ∃ a : Fin n → Arc,
      (∀ e, (a e).carrier ⊆ frontier (P i)) ∧
      (∀ x ∈ frontier (P i), ∃ e, x ∈ (a e).carrier) ∧
      (∀ e f, e ≠ f → Disjoint (Beta.arcOpen (a e)) (a f).carrier) ∧
      (∀ e, Disjoint (Beta.arcOpen (a e)) ((sites T ∪ extra : Finset Plane) : Set Plane)) ∧
      ∀ e, ∃ j : Option (Fin 3), j ≠ some i ∧ (a e).carrier ⊆ neighborBoundary X P j := by
  obtain ⟨p,hp,q,hq,hp',hq',hpq⟩ := two_anchors h T i
  let M := sites T ∪ extra
  obtain ⟨n,a,hs,hc,hd,hm⟩ := Delta.finite_jordan_partition
    (Alpha.jordanPieceTopology _ (h.jordan i)).2.2.2.2 (M : Set Plane) M.finite_toSet
    p q hp' hq' hpq (Finset.mem_union_left _ hp) (Finset.mem_union_left _ hq)
  refine ⟨n,a,hs,hc,hd,hm,?_⟩
  intro e
  refine continuous_edge_neighbor h T i _ (hs e) (disjoint_left.mpr ?_)
  intro x hx hx'
  exact disjoint_left.mp (hm e) hx (Finset.mem_union_left _ hx')

#print axioms two_anchors
#print axioms unique_neighbor
#print axioms owned_curve_partition
end RegularPolygonJordan.Physical

