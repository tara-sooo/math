import CurvedJ3.PhysicalEdges

set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Physical
open CurvedDudeney Set
open scoped Classical
variable {X : Set Plane} {P : Fin 3 → Set Plane}

/-- The entire physical seam graph is supported by just the host rim and the
two actual crosscuts. This is equality of point sets (including vertices),
not just coverage of almost all of a boundary. -/
def skeleton (X : Set Plane) (P : Fin 3 → Set Plane) : Set Plane :=
  frontier X ∪ ⋃ i, frontier (P i)

theorem skeleton_eq (h : Partition X P) (T : TwoCuts X P) :
    skeleton X P = frontier X ∪ (T.first.cut.arc.carrier ∪ T.second.cut.arc.carrier) := by
  ext x
  constructor
  · rintro (hb | hx)
    · exact Or.inl hb
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hm := (h.closed i).closure_eq.le (frontier_subset_closure hi)
    by_cases hI : x ∈ interior X
    · obtain ⟨j,hj,hj'⟩ := h.other_owner hi hI
      exact Or.inr (Alpha.twoCuts_contact T hj.symm hm hj')
    · left
      rw [h.closed_host.frontier_eq]
      exact ⟨h.subset_host i hm,hI⟩
  · rintro (hx | hF | hS)
    · exact Or.inl hx
    · obtain ⟨(h0|h1),h2⟩ := (Alpha.twoCuts_intersections T).1.ge hF
      · exact Or.inr (mem_iUnion.mpr ⟨T.labels 0,h.common_frontier
          (T.labels.injective.ne (by decide : (0 : Fin 3) ≠ 2)) h0 h2⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨T.labels 1,h.common_frontier
          (T.labels.injective.ne (by decide : (1 : Fin 3) ≠ 2)) h1 h2⟩)
    · obtain ⟨h0,h1⟩ := (Alpha.twoCuts_intersections T).2.ge hS
      exact Or.inr (mem_iUnion.mpr ⟨T.labels 0,h.common_frontier
        (T.labels.injective.ne (by decide : (0 : Fin 3) ≠ 1)) h0 h1⟩)

/-- No two of these three physical curves meet away from a *true* multisite.
In particular the construction needs no planar incidence inequality nor
any generic-position perturbation. -/
theorem core_curves_intersections (h : Partition X P) (T : TwoCuts X P) :
    frontier X ∩ T.first.cut.arc.carrier ⊆ (sites T : Set Plane) ∧
    frontier X ∩ T.second.cut.arc.carrier ⊆ (sites T : Set Plane) ∧
    T.first.cut.arc.carrier ∩ T.second.cut.arc.carrier ⊆ (sites T : Set Plane) := by
  refine ⟨fun x hx => (firstEndpoint_site h T ((Alpha.first_cut_frontier_iff T hx.1).mp hx.2)).1,
    fun x hx => (secondEndpoint_site h T ((Alpha.second_cut_frontier_iff T hx.1).mp hx.2)).1,
    fun x hx => (secondEndpoint_site h T (both_cuts_second_endpoint T hx.1 hx.2)).1⟩

#print axioms skeleton_eq
#print axioms core_curves_intersections

/-- An actual finite embedded arc set. This statement stores carriers, rather
than incidences of a separately hypothesized combinatorial graph. -/
def ArcCover (A M : Set Plane) : Prop :=
  ∃ n : ℕ, ∃ e : Fin n → Arc,
    (∀ i, (e i).carrier ⊆ A) ∧ (∀ x ∈ A, ∃ i, x ∈ (e i).carrier) ∧
    (∀ i j, i ≠ j → Disjoint (Beta.arcOpen (e i)) (e j).carrier) ∧
    (∀ i, Disjoint (Beta.arcOpen (e i)) M)

private theorem ArcCover.union {A B M : Set Plane} (a : ArcCover A M) (b : ArcCover B M)
    (H : A ∩ B ⊆ M) : ArcCover (A ∪ B) M := by
  obtain ⟨n,e,ha,hc,hd,hm⟩ := a
  obtain ⟨m,f,hb,hc',hd',hm'⟩ := b
  let V := Fin n ⊕ Fin m
  let g : V → Arc := Sum.elim e f
  let u := Fintype.equivFin V
  have hg (i : V) : (g i).carrier ⊆ A ∪ B := by
    cases i with
    | inl i => exact (ha i).trans subset_union_left
    | inr i => exact (hb i).trans subset_union_right
  have hh (x : Plane) (hx : x ∈ A ∪ B) : ∃ i, x ∈ (g i).carrier := by
    rcases hx with hx | hx
    · obtain ⟨i,hi⟩ := hc x hx
      exact ⟨.inl i,hi⟩
    · obtain ⟨i,hi⟩ := hc' x hx
      exact ⟨.inr i,hi⟩
  have dg (i j : V) (hne : i ≠ j) : Disjoint (Beta.arcOpen (g i)) (g j).carrier := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hd i j (fun he => hne (congrArg Sum.inl he))
      | inr j => exact disjoint_left.mpr fun _ hx hy =>
          disjoint_left.mp (hm i) hx (H ⟨ha i hx.1,hb j hy⟩)
    | inr i =>
      cases j with
      | inr j => exact hd' i j (fun he => hne (congrArg Sum.inr he))
      | inl j => exact disjoint_left.mpr fun _ hx hy =>
          disjoint_left.mp (hm' i) hx (H ⟨ha j hy,hb i hx.1⟩)
  have mg (i : V) : Disjoint (Beta.arcOpen (g i)) M := by
    cases i with
    | inl i => exact hm i
    | inr i => exact hm' i
  refine ⟨_,fun i => g (u.symm i),fun i => hg _,?_,?_,fun i => mg _⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hh x hx
    exact ⟨u i,by simpa only [Equiv.symm_apply_apply] using hi⟩
  · intro i j hij
    exact dg _ _ (u.symm.injective.ne hij)

/-- One finite family of *physical* edges covers the full seam and rim
exactly. Distinct members meet only at endpoints, even when the boundaries
are nonrectifiable. No independently chosen material partitions need to be
matched across a wild seam. -/
theorem physical_graph (h : Partition X P) (hc : Convex ℝ X) (extra : Finset Plane) :
    ∃ T : TwoCuts X P, ArcCover (skeleton X P) ((sites T ∪ extra : Finset Plane) : Set Plane) := by
  have hX := h.jordan_of_convex hc
  obtain ⟨T⟩ := h.cuts hX
  let M := sites T ∪ extra
  have sitesM : (sites T : Set Plane) ⊆ (M : Set Plane) := fun _ hx => Finset.mem_union_left _ hx
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp (show 1 < (Alpha.firstEndpoints T).card by
    rw [Alpha.firstEndpoints_card]; decide)
  have hR : ArcCover (frontier X) (M : Set Plane) := Delta.finite_jordan_partition
    (Alpha.jordanPieceTopology X hX).2.2.2.2 _ M.finite_toSet p q
    (Alpha.firstEndpoints_frontier T hp) (Alpha.firstEndpoints_frontier T hq) hpq
    (sitesM (firstEndpoint_site h T hp).1) (sitesM (firstEndpoint_site h T hq).1)
  have hF : ArcCover T.first.cut.arc.carrier (M : Set Plane) :=
    Delta.finite_arc_partition _ _ M.finite_toSet
  have hS : ArcCover T.second.cut.arc.carrier (M : Set Plane) :=
    Delta.finite_arc_partition _ _ M.finite_toSet
  obtain ⟨a,b,c⟩ := core_curves_intersections h T
  refine ⟨T,?_⟩
  rw [skeleton_eq h T]
  apply hR.union (hF.union hS (c.trans sitesM))
  rintro x ⟨hx,hf|hs⟩
  · exact sitesM (a ⟨hx,hf⟩)
  · exact sitesM (b ⟨hx,hs⟩)

/-- The open complement has exactly the exterior and the genuine material
interiors, with no leftover gap or artificial face. -/
theorem off_graph (h : Partition X P) (x : Plane) :
    x ∉ skeleton X P ↔ x ∉ X ∨ ∃ i, x ∈ interior (P i) := by
  constructor
  · intro hx
    by_cases hX : x ∈ X
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (h.cover.ge hX)
      right
      refine ⟨i,?_⟩
      by_contra hni
      exact hx (Or.inr (mem_iUnion.mpr ⟨i,show x ∈ frontier (P i) from ⟨subset_closure hi,hni⟩⟩))
    · exact Or.inl hX
  · rintro (ho|⟨i,hi⟩) hg
    · rcases hg with hr | hr
      · exact ho (h.closed_host.closure_eq.le hr.1)
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hr
        exact ho (h.subset_host j ((h.closed j).closure_eq.le hj.1))
    · rcases hg with hr | hr
      · exact hr.2 (interior_mono (h.subset_host i) hi)
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hr
        by_cases he : j = i
        · exact hj.2 (he ▸ hi)
        · exact (h.common_frontier he.symm (interior_subset hi) ((h.closed j).closure_eq.le hj.1)).2 hi

theorem material_face (h : Partition X P) (i : Fin 3) {x : Plane} (hx : x ∈ interior (P i)) :
    connectedComponentIn (skeleton X P)ᶜ x = interior (P i) := by
  let A := connectedComponentIn (skeleton X P)ᶜ x
  have hi : interior (P i) ⊆ (skeleton X P)ᶜ := fun z hz => (off_graph h z).2 (Or.inr ⟨i,hz⟩)
  have hind : interior (P i) ⊆ A := (Alpha.jordanPieceTopology _ (h.jordan i)).2.2.1.isPreconnected.subset_connectedComponentIn hx hi
  have cover : A ⊆ interior (P i) ∪ (P i)ᶜ := by
    intro z hz
    by_cases hh : z ∈ interior (P i)
    · exact Or.inl hh
    · right
      intro hh'
      exact connectedComponentIn_subset (skeleton X P)ᶜ x hz
        (Or.inr (mem_iUnion.mpr ⟨i,show z ∈ frontier (P i) from ⟨subset_closure hh',hh⟩⟩))
  have hDd : Disjoint (interior (P i)) (P i)ᶜ :=
    disjoint_left.mpr fun _ h1 h2 => h2 (interior_subset h1)
  have hs : IsPreconnected A := isPreconnected_connectedComponentIn
  exact subset_antisymm ((hs.subset_or_subset isOpen_interior (h.closed i).isOpen_compl hDd cover).resolve_right
    (fun he => he (hind hx) (interior_subset hx))) hind

private theorem outside_jordan {Y : Set Plane} (h : IsJordanPiece Y) : IsConnected Yᶜ := by
  obtain ⟨C,hC,rfl⟩ := h
  rw [Alpha.jordanInside_eq_upstream]
  have he : (C ∪ Schoenflies.inside C)ᶜ = Schoenflies.outside C := by
    ext x
    constructor
    · intro hx
      have hc : x ∉ C := fun h' => hx (Or.inl h')
      exact ⟨hc,fun hh => hx (Or.inr ⟨hc,hh⟩)⟩
    · rintro ⟨hn,hb⟩ (hc|hI)
      · exact hn hc
      · exact hb hI.2
  rw [he]
  exact (Alpha.jordan_separates hC).isConnected_outside

theorem exterior_face (h : Partition X P) (hc : Convex ℝ X) {x : Plane} (hx : x ∉ X) :
    connectedComponentIn (skeleton X P)ᶜ x = Xᶜ := by
  let A := connectedComponentIn (skeleton X P)ᶜ x
  have hi : Xᶜ ⊆ (skeleton X P)ᶜ := fun z hz => (off_graph h z).2 (Or.inl hz)
  have hind : Xᶜ ⊆ A := (outside_jordan (h.jordan_of_convex hc)).isPreconnected.subset_connectedComponentIn hx hi
  have cov : A ⊆ Xᶜ ∪ interior X := by
    intro z hz
    rcases (off_graph h z).1 (connectedComponentIn_subset _ x hz) with hO | ⟨i,hI⟩
    · exact Or.inl hO
    · exact Or.inr (interior_mono (h.subset_host i) hI)
  have hDd : Disjoint Xᶜ (interior X) := disjoint_left.mpr fun _ h1 h2 => h1 (interior_subset h2)
  have hs : IsPreconnected A := isPreconnected_connectedComponentIn
  exact subset_antisymm ((hs.subset_or_subset h.closed_host.isOpen_compl isOpen_interior hDd cov).resolve_right
    (fun he => hx (interior_subset (he (hind hx))))) hind

#print axioms physical_graph
#print axioms material_face
#print axioms exterior_face

/-- The actual graph of edge carriers is connected; a sphere or planar
Euler formula is not needed for this conclusion. -/
theorem graph_connected (h : Partition X P) (hc : Convex ℝ X) (T : TwoCuts X P) :
    IsConnected (skeleton X P) := by
  have hR := (Alpha.jordanCurve_iff_upstream.mp
    (Alpha.jordanPieceTopology X (h.jordan_of_convex hc)).2.2.2.2).isConnected
  have hF := (Alpha.arc_upstream T.first.cut.arc).isArc.isConnected
  have hS := (Alpha.arc_upstream T.second.cut.arc).isArc.isConnected
  have hRF := IsConnected.union
    (show (frontier X ∩ T.first.cut.arc.carrier).Nonempty from
      ⟨_,T.first.cut.startOn,Alpha.arc_start_mem _⟩) hR hF
  let x := T.second.cut.arc.start
  have hxe : x ∈ Alpha.secondEndpoints T := by simp [x,Alpha.secondEndpoints]
  have hxs := Alpha.secondEndpoints_subset T hxe
  have hxi : x ∈ frontier X ∪ T.first.cut.arc.carrier := by
    by_cases hi : x ∈ interior X
    · right
      have hh := owners_card_cuts h T hxs
      rw [(interior_triple_iff h T hi).mpr hxe] at hh
      by_contra hn
      simp only [if_neg hn, if_pos (second_endpoint_mem_cut T hxe)] at hh
      omega
    · exact Or.inl ⟨subset_closure hxs,hi⟩
  rw [skeleton_eq h T,← union_assoc]
  exact IsConnected.union ⟨x,hxi,Alpha.arc_start_mem _⟩ hRF hS
#print axioms graph_connected

end RegularPolygonJordan.Physical
