import CurvedDudeney.Alpha.Budget

/-!
# The physical incidence budget on an arbitrary Jordan host

The input here is an actual cover by closed Jordan disks with disjoint ambient
interiors.  Neither finitely many contacts nor rectifiability is a hypothesis.
For three disks the geometric two-crosscut extraction of the earlier project
replaces the planar-graph inequality.  Membership below is actual point
membership, including all common frontiers.
-/

set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Physical
open Set CurvedDudeney
open scoped Classical BigOperators

/-- A physical placement: the three clauses are exactly the piece and cover
conditions of the dissection, for any number of pieces and any host. -/
structure Partition {k : ℕ} (X : Set Plane) (P : Fin k → Set Plane) : Prop where
  jordan : ∀ i, IsJordanPiece (P i)
  cover : (⋃ i, P i) = X
  disj : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))

variable {k : ℕ} {X : Set Plane} {P : Fin k → Set Plane}

theorem Partition.closed (h : Partition X P) (i : Fin k) : IsClosed (P i) :=
  (Alpha.jordanPieceTopology _ (h.jordan i)).1.isClosed

theorem Partition.closed_host (h : Partition X P) : IsClosed X := by
  rw [← h.cover]
  exact isClosed_iUnion_of_finite h.closed

theorem Partition.subset_host (h : Partition X P) (i : Fin k) : P i ⊆ X :=
  (subset_iUnion P i).trans h.cover.le

theorem Partition.common_frontier (h : Partition X P) {x : Plane} {i j : Fin k}
    (hne : i ≠ j) (hi : x ∈ P i) (hj : x ∈ P j) : x ∈ frontier (P i) := by
  rw [(h.closed i).frontier_eq]
  exact ⟨hi, fun hx => disjoint_left.mp
    (Alpha.interior_disjoint_closed (Alpha.jordanPieceTopology _ (h.jordan j)).2.2.2.1
      (h.disj hne)) hx hj⟩

/-- At an ordinary interior two-owner point, both frontiers agree on an
ambient neighborhood, and every other piece misses that same neighborhood.
The result is true for any finite number of labels. -/
theorem Partition.ordinary (h : Partition X P) {x : Plane} {i j : Fin k}
    (hx : x ∈ interior X) (hij : i ≠ j) (hi : x ∈ P i) (hj : x ∈ P j)
    (only : ∀ l, x ∈ P l → l = i ∨ l = j) :
    ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧ U ⊆ interior X ∧
      (∀ l, l ≠ i → l ≠ j → Disjoint U (P l)) ∧
      x ∈ frontier (P i) ∩ frontier (P j) ∧
      frontier (P i) ∩ U = frontier (P j) ∩ U := by
  let U := interior X ∩ ⋂ l : {l : Fin k // l ≠ i ∧ l ≠ j}, (P l.1)ᶜ
  have ho : IsOpen U := isOpen_interior.inter
    (isOpen_iInter_of_finite fun l => (h.closed l.1).isOpen_compl)
  have hpres : x ∈ U := ⟨hx, mem_iInter.mpr fun l hl =>
    (only l.1 hl).elim l.2.1 l.2.2⟩
  have hmiss (l : Fin k) (hne : l ≠ i) (hn' : l ≠ j) : Disjoint U (P l) :=
    disjoint_left.mpr fun _ hu hl => (mem_iInter.mp hu.2 ⟨l,hne,hn'⟩) hl
  have hc : U ⊆ P i ∪ P j := by
    intro y hy
    obtain ⟨l,hl⟩ := mem_iUnion.mp (h.cover.ge (interior_subset hy.1))
    by_cases hli : l = i
    · exact Or.inl (hli ▸ hl)
    by_cases hlj : l = j
    · exact Or.inr (hlj ▸ hl)
    exact (disjoint_left.mp (hmiss l hli hlj) hy hl).elim
  have forward (a b : Fin k) (hne : a ≠ b) (hU : U ⊆ P a ∪ P b) :
      frontier (P a) ∩ U ⊆ frontier (P b) ∩ U := by
    rintro y ⟨hy,hyU⟩
    have hya : y ∈ P a := (h.closed a).closure_eq.le (frontier_subset_closure hy)
    have hyb : y ∈ P b := by
      by_contra hn
      have hs : U ∩ (P b)ᶜ ⊆ P a := fun z hz => (hU hz.1).resolve_right hz.2
      exact hy.2 ((ho.inter (h.closed b).isOpen_compl).subset_interior_iff.mpr hs ⟨hyU,hn⟩)
    exact ⟨h.common_frontier hne.symm hyb hya, hyU⟩
  exact ⟨U,ho,hpres,inter_subset_left,hmiss,
    ⟨h.common_frontier hij hi hj,h.common_frontier hij.symm hj hi⟩,subset_antisymm (forward i j hij hc)
    (forward j i hij.symm (by rw [union_comm]; exact hc))⟩

/-- The actual material membership multiplicity, not an abstract incidence
assignment. At an interior point the exterior disk is not counted. -/
def owners (P : Fin k → Set Plane) (x : Plane) : Finset (Fin k) :=
  Finset.univ.filter fun i => x ∈ P i

@[simp] theorem mem_owners {P : Fin k → Set Plane} {x : Plane} {i : Fin k} :
    i ∈ owners P x ↔ x ∈ P i := by simp [owners]

theorem Partition.jordan_of_convex [NeZero k] (h : Partition X P) (hX : Convex ℝ X) :
    IsJordanPiece X := by
  have hc : IsCompact X := by rw [← h.cover]; exact isCompact_iUnion fun i =>
    (Alpha.jordanPieceTopology _ (h.jordan i)).1
  have hn := (Alpha.jordanPieceTopology _ (h.jordan 0)).2.1
  exact Eta.convexJordan _ hX hc (hn.mono (interior_mono (h.subset_host 0)))

section Three
variable {X : Set Plane} {P : Fin 3 → Set Plane}

theorem Partition.cuts (h : Partition X P) (hX : IsJordanPiece X) :
    Nonempty (TwoCuts X P) := Alpha.twoCuts_of_partition hX h.jordan h.cover h.disj

/-- Every additional owner corresponds to one of the two physical cuts
through the point. Applies on the full host, not merely on the rim. -/
theorem owners_card_cuts (h : Partition X P) (T : TwoCuts X P) {x : Plane} (hx : x ∈ X) :
    (owners P x).card = 1 +
      (if x ∈ T.first.cut.arc.carrier then 1 else 0) +
      (if x ∈ T.second.cut.arc.carrier then 1 else 0) := by
  let A := x ∈ P (T.labels 0)
  let B := x ∈ P (T.labels 1)
  let C := x ∈ P (T.labels 2)
  have hmap : (owners P x).map T.labels.symm.toEmbedding =
      Finset.univ.filter (fun j => x ∈ P (T.labels j)) := by
    ext j
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,mem_owners]
    constructor
    · rintro ⟨i,hi,he⟩
      have hh : i = T.labels j := by simpa using congrArg T.labels he
      exact hh ▸ hi
    · intro hj
      exact ⟨T.labels j,hj,by simp⟩
  have hc : (owners P x).card =
      (if A then 1 else 0) + (if B then 1 else 0) + (if C then 1 else 0) := by
    simpa only [Finset.card_map,Finset.card_filter,Fin.sum_univ_three,A,B,C] using
      congrArg Finset.card hmap
  have hs : A ∨ B ∨ C := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h.cover.ge hx)
    obtain ⟨i,rfl⟩ := T.labels.surjective i
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  obtain ⟨hF,hS⟩ := Alpha.twoCuts_intersections T
  have hi : x ∈ T.first.cut.arc.carrier ↔ (A ∨ B) ∧ C := by rw [← hF]; rfl
  have hj : x ∈ T.second.cut.arc.carrier ↔ A ∧ B := by rw [← hS]; rfl
  rw [hc]
  by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;> simp_all

theorem owners_card_rim (h : Partition X P) (T : TwoCuts X P) {x : Plane}
    (hx : x ∈ frontier X) :
    (owners P x).card = 1 + (if x ∈ Alpha.firstEndpoints T then 1 else 0) +
      (if x ∈ Alpha.secondEndpoints T then 1 else 0) := by
  rw [owners_card_cuts h T (h.closed_host.closure_eq.le (frontier_subset_closure hx))]
  simp only [Alpha.first_cut_frontier_iff T hx, Alpha.second_cut_frontier_iff T hx]

/-- A point in both cuts must be an endpoint of the second cut: its open
part is inside one side of the first cut, and misses the other closed side. -/
theorem both_cuts_second_endpoint (T : TwoCuts X P) {x : Plane}
    (ha : x ∈ T.first.cut.arc.carrier) (hb : x ∈ T.second.cut.arc.carrier) :
    x ∈ Alpha.secondEndpoints T := by
  by_contra hn
  have hx := T.second.cut.inside ⟨hb,by
    simpa only [Alpha.secondEndpoints,Finset.mem_insert,Finset.mem_singleton,
      mem_insert_iff,mem_singleton_iff] using hn⟩
  have hf := T.first.meet.ge ha
  cases hs : T.splitLeft
  · have hr : x ∈ interior T.first.right := by simpa [hs] using hx
    exact disjoint_left.mp (Alpha.interior_disjoint_closed
      (Alpha.jordanPieceTopology _ T.first.leftJordan).2.2.2.1
      T.first.disjointInterior.symm) hr hf.1
  · have hl : x ∈ interior T.first.left := by simpa [hs] using hx
    exact disjoint_left.mp (Alpha.interior_disjoint_closed
      (Alpha.jordanPieceTopology _ T.first.rightJordan).2.2.2.1
      T.first.disjointInterior) hl hf.2

theorem interior_endpoint_first (T : TwoCuts X P) {x : Plane}
    (he : x ∈ Alpha.secondEndpoints T) (hx : x ∈ interior X) :
    x ∈ T.first.cut.arc.carrier := by
  have hf := Alpha.secondEndpoints_parent_frontier T he
  have hc := (Alpha.jordanPieceTopology _ (Alpha.secondParent_jordan T)).1.isClosed
  have hm := hc.closure_eq.le (frontier_subset_closure hf)
  by_contra hn
  rcases Alpha.split_interior_cover T.first ⟨hx,hn⟩ with hl | hr
  · cases hs : T.splitLeft
    · have hm' : x ∈ T.first.right := by simpa [hs] using hm
      exact disjoint_left.mp (Alpha.interior_disjoint_closed
        (Alpha.jordanPieceTopology _ T.first.rightJordan).2.2.2.1 T.first.disjointInterior) hl hm'
    · exact hf.2 (by simpa [hs] using hl)
  · cases hs : T.splitLeft
    · exact hf.2 (by simpa [hs] using hr)
    · have hm' : x ∈ T.first.left := by simpa [hs] using hm
      exact disjoint_left.mp (Alpha.interior_disjoint_closed
        (Alpha.jordanPieceTopology _ T.first.leftJordan).2.2.2.1 T.first.disjointInterior.symm) hr hm'

theorem second_endpoint_mem_cut (T : TwoCuts X P) {x : Plane}
    (he : x ∈ Alpha.secondEndpoints T) : x ∈ T.second.cut.arc.carrier := by
  simp only [Alpha.secondEndpoints,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact Alpha.arc_start_mem _
  · exact Alpha.arc_finish_mem _

theorem interior_triple_iff (h : Partition X P) (T : TwoCuts X P) {x : Plane}
    (hx : x ∈ interior X) : (owners P x).card = 3 ↔ x ∈ Alpha.secondEndpoints T := by
  rw [owners_card_cuts h T (interior_subset hx)]
  constructor
  · intro hc
    by_cases hf : x ∈ T.first.cut.arc.carrier <;> by_cases hs : x ∈ T.second.cut.arc.carrier
    · exact both_cuts_second_endpoint T hf hs
    all_goals simp_all
  · intro he
    simp [interior_endpoint_first T he hx, second_endpoint_mem_cut T he]


/-- The exterior roots are defined by endpoint geometry and tested against
actual membership below. No fictitious unsplit tips are counted. -/
def rimSites (T : TwoCuts X P) : Finset Plane :=
  Alpha.firstEndpoints T ∪ (Alpha.secondEndpoints T).filter (fun x => x ∈ frontier X)

def innerSites (T : TwoCuts X P) : Finset Plane :=
  (Alpha.secondEndpoints T).filter (fun x => x ∈ interior X)

theorem mem_rimSites (h : Partition X P) (T : TwoCuts X P) (x : Plane) :
    x ∈ rimSites T ↔ x ∈ frontier X ∧ 2 ≤ (owners P x).card := by
  simp only [rimSites, Finset.mem_union, Finset.mem_filter]
  constructor
  · intro H
    have hx : x ∈ frontier X := H.elim (Alpha.firstEndpoints_frontier T) And.right
    refine ⟨hx,?_⟩
    rw [owners_card_rim h T hx]
    rcases H with h₁ | ⟨h₂,_⟩
    · simp [h₁]
    · simp [h₂]
  · rintro ⟨hx,hc⟩
    rw [owners_card_rim h T hx] at hc
    by_cases h₁ : x ∈ Alpha.firstEndpoints T
    · exact Or.inl h₁
    · simp [h₁] at hc
      by_contra! hn
      simp_all

theorem mem_innerSites (h : Partition X P) (T : TwoCuts X P) (x : Plane) :
    x ∈ innerSites T ↔ x ∈ interior X ∧ (owners P x).card = 3 := by
  rw [innerSites,Finset.mem_filter]
  exact ⟨fun H => ⟨H.2,(interior_triple_iff h T H.2).mpr H.1⟩,
    fun H => ⟨(interior_triple_iff h T H.1).mp H.2,H.1⟩⟩

/-- The exact resource equality for every three-cell Jordan host. Counts
actual exterior multiplicity, including both occurrences at a three-owner
rim point, not just the cardinality of its support. -/
theorem resource_four (h : Partition X P) (T : TwoCuts X P) :
    (∑ x ∈ rimSites T, ((owners P x).card - 1)) + (innerSites T).card = 4 := by
  let E := Alpha.firstEndpoints T
  let F := (Alpha.secondEndpoints T).filter (fun x => x ∈ frontier X)
  let R := rimSites T
  have hr : R = E ∪ F := rfl
  have hterm (x : Plane) (hx : x ∈ R) :
      (owners P x).card - 1 = (if x ∈ E then 1 else 0) + (if x ∈ F then 1 else 0) := by
    have hx' := ((mem_rimSites h T x).mp hx).1
    have hf : x ∈ F ↔ x ∈ Alpha.secondEndpoints T := by simp [F,hx']
    rw [owners_card_rim h T hx']
    by_cases he : x ∈ E <;> by_cases hs : x ∈ F
    all_goals simp_all [E]
  have heqE : R.filter (fun x => x ∈ E) = E := by ext x; simp [hr]
  have heqF : R.filter (fun x => x ∈ F) = F := by ext x; simp [hr]
  have hsum : (∑ x ∈ R, ((owners P x).card - 1)) = 2 + F.card := by
    calc
      _ = ∑ x ∈ R, ((if x ∈ E then 1 else 0) + (if x ∈ F then 1 else 0)) :=
        Finset.sum_congr rfl hterm
      _ = (R.filter (fun x => x ∈ E)).card + (R.filter (fun x => x ∈ F)).card := by
        rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
      _ = _ := by rw [heqE,heqF,show E.card = 2 from Alpha.firstEndpoints_card T]
  have hpartition : F = (Alpha.secondEndpoints T).filter (fun x => x ∉ interior X) := by
    ext x
    simp only [F, Finset.mem_filter, h.closed_host.frontier_eq]
    exact ⟨fun z => ⟨z.1,z.2.2⟩,fun z => ⟨z.1,Alpha.secondEndpoints_subset T z.1,z.2⟩⟩
  have hb := Finset.card_filter_add_card_filter_not (s := Alpha.secondEndpoints T)
    (fun x => x ∈ interior X)
  rw [← hpartition, Alpha.secondEndpoints_card] at hb
  change (innerSites T).card + F.card = 2 at hb
  change (∑ x ∈ R, ((owners P x).card - 1)) + (innerSites T).card = 4
  omega

/-- An interface expressed entirely in terms of the given sets.  At no
point does the caller supply a graph, a decomposition into arcs, or a finite
set of bad contacts. -/
def HasResourceFour (X : Set Plane) (P : Fin 3 → Set Plane) : Prop :=
  ∃ R I : Finset Plane,
    (∀ x, x ∈ R ↔ x ∈ frontier X ∧ 2 ≤ (owners P x).card) ∧
    (∀ x, x ∈ I ↔ x ∈ interior X ∧ (owners P x).card = 3) ∧
    (∑ x ∈ R, ((owners P x).card - 1)) + I.card = 4

theorem resource_of_jordan_partition (h : Partition X P) (hX : IsJordanPiece X) :
    HasResourceFour X P := by
  obtain ⟨T⟩ := h.cuts hX
  exact ⟨rimSites T,innerSites T,mem_rimSites h T,mem_innerSites h T,resource_four h T⟩

/-- Both placements are recovered directly from the same given dissection;
the second may use independent reflections. Convexity is all that the
regular polygon hosts contribute to this step. -/
theorem both_resources {Y : Set Plane} (hx : Convex ℝ X) (hy : Convex ℝ Y)
    (D : Dissection X Y 3) :
    HasResourceFour X D.pieces ∧ HasResourceFour Y (fun i => D.motion i '' D.pieces i) := by
  let hs : Partition X D.pieces := ⟨D.jordan,D.sourceCover,D.sourceDisjoint⟩
  let ht : Partition Y (fun i => D.motion i '' D.pieces i) :=
    ⟨fun i => Alpha.jordanPiece_image (D.motion i).toHomeomorph (D.jordan i),
      D.targetCover,D.targetDisjoint⟩
  exact ⟨resource_of_jordan_partition hs (hs.jordan_of_convex hx),
    resource_of_jordan_partition ht (ht.jordan_of_convex hy)⟩

#print axioms Partition.ordinary
#print axioms resource_of_jordan_partition
#print axioms both_resources

end Three
end RegularPolygonJordan.Physical

