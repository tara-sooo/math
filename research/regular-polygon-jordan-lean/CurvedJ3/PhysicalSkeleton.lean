import PhysicalEdges
import CurvedDudeney.Beta.RoundTwoFinite
import CurvedDudeney.Alpha.Extraction
import Schoenflies.MatchedArc

-- START CoreGraph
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
        · exact (h.common_frontier (Ne.symm he) (interior_subset hi) ((h.closed j).closure_eq.le hj.1)).2 hi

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
-- END CoreGraph

-- START StraightCarriers
/-!
# Maximal straight carriers on an arbitrary Jordan frontier

The carrier is the underlying set, so reverse parametrizations do not produce
two carriers. All conclusions refer to the actual ambient straight segments.
-/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Straight
open Set CurvedDudeney Function
open scoped Classical

def MaximalIn (C A : Set Plane) : Prop :=
  (∃ u v : Plane, u ≠ v ∧ A = segment ℝ u v) ∧ A ⊆ C ∧
  ∀ u v : Plane, A ⊆ segment ℝ u v → segment ℝ u v ⊆ C → segment ℝ u v = A

theorem extends_maximally {C : Set Plane} (hc : IsCompact C) {p q : Plane} (hn : p ≠ q)
    (hpq : segment ℝ p q ⊆ C) : ∃ A, MaximalIn C A ∧ segment ℝ p q ⊆ A := by
  obtain ⟨u,v,huv,hpq',hsub,hmax⟩ := Beta.maximal_segment_contains_extensions C hc p q hn hpq
  exact ⟨segment ℝ u v, ⟨⟨u,v,huv,rfl⟩,hsub,fun a b hs h =>
    subset_antisymm (hmax a b (hpq'.trans hs) h) hs⟩,hpq'⟩

theorem MaximalIn.convex {C A : Set Plane} (h : MaximalIn C A) : Convex ℝ A := by
  obtain ⟨u,v,_,rfl⟩ := h.1
  exact convex_segment (𝕜 := ℝ) u v

/-- Two distinct straight maxima have at most one common point, even on a
nonrectifiable Jordan curve (in fact whenever the enclosing set is compact). -/
theorem MaximalIn.eq_of_shared {C A B : Set Plane} (hc : IsCompact C)
    (ha : MaximalIn C A) (hb : MaximalIn C B) {p q : Plane} (hpq : p ≠ q)
    (hp : p ∈ A) (hq : q ∈ A) (hp' : p ∈ B) (hq' : q ∈ B) : A = B := by
  have hs := ha.convex.segment_subset hp hq
  have ht := hb.convex.segment_subset hp' hq'
  obtain ⟨u,v,_,_,huv,hmax⟩ := Beta.maximal_segment_contains_extensions C hc p q hpq
    (hs.trans ha.2.1)
  have hA : A ⊆ segment ℝ u v := by
    obtain ⟨a,b,_,he⟩ := ha.1
    exact he.le.trans (hmax a b (hs.trans he.le) (he.ge.trans ha.2.1))
  have hB : B ⊆ segment ℝ u v := by
    obtain ⟨a,b,_,he⟩ := hb.1
    exact he.le.trans (hmax a b (ht.trans he.le) (he.ge.trans hb.2.1))
  exact (ha.2.2 u v hA huv).symm.trans (hb.2.2 u v hB huv)

theorem curve_compact {C : Set Plane} (h : IsJordanCurve C) : IsCompact C := by
  obtain ⟨f,hf,_,rfl⟩ := h
  exact isCompact_range hf

/-- In one compact chart there is a finite set detecting every subarc of
a specified diameter. We use a finite net of *parameters*, not arclength. -/
theorem arc_grid (a : Arc) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : Set Plane, M.Finite ∧ ∀ b : Arc, b.carrier ⊆ a.carrier →
      δ ≤ dist b.start b.finish → (b.carrier ∩ M).Nonempty := by
  obtain ⟨ε,hε,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous a.continuous) δ hδ
  obtain ⟨T,hT,hcov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ (X := ArcParameter)).totallyBounded (ε/4) (by positivity)
  refine ⟨a.point '' T,hT.image _,?_⟩
  intro b hba hsize
  obtain ⟨l,r,_,he⟩ := Beta.arc_interval_of_containment a b hba
  obtain ⟨s,hs,hs'⟩ := he.le (Beta.arcEnd_mem b false)
  obtain ⟨t,ht,ht'⟩ := he.le (Beta.arcEnd_mem b true)
  have hst : ε ≤ dist s t := by
    by_contra! H
    have hh := hu H
    change a.point s = b.start at hs'
    change a.point t = b.finish at ht'
    rw [hs',ht'] at hh
    exact (not_lt_of_ge hsize) hh
  have hw : ε ≤ (r : ℝ) - (l : ℝ) := by
    change ε ≤ dist (s : ℝ) (t : ℝ) at hst
    have hh : |(s : ℝ) - (t : ℝ)| ≤ (r : ℝ) - (l : ℝ) :=
      abs_le.mpr ⟨by linarith [show (t : ℝ) ≤ r from ht.2,show (l : ℝ) ≤ s from hs.1],
        by linarith [show (s : ℝ) ≤ r from hs.2,show (l : ℝ) ≤ t from ht.1]⟩
    exact (show ε ≤ |(s:ℝ) - (t:ℝ)| by simpa only [Real.dist_eq] using hst).trans hh
  let z : ArcParameter := ⟨((l:ℝ)+(r:ℝ))/2,
    ⟨by linarith [l.2.1,r.2.1],by linarith [l.2.2,r.2.2]⟩⟩
  have hz := hcov (Set.mem_univ z)
  simp only [mem_iUnion,Metric.mem_ball] at hz
  obtain ⟨q,hq,hd⟩ := hz
  change dist (z : ℝ) (q : ℝ) < ε/4 at hd
  rw [Real.dist_eq,abs_lt] at hd
  have hq' : q ∈ Set.Icc l r := by
    change (l : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (r : ℝ)
    change -(ε/4) < ((l : ℝ)+(r : ℝ))/2 - (q : ℝ) ∧
      ((l : ℝ)+(r : ℝ))/2 - (q : ℝ) < ε/4 at hd
    constructor <;> linarith
  exact ⟨a.point q,he.ge ⟨q,hq',rfl⟩,q,hq,rfl⟩

/-- A connected subset of a union of two closed sets which avoids their
overlap is all on one side. -/
theorem side_of_closed {A B W : Set Plane} (hA : IsClosed A) (hB : IsClosed B)
    (hW : IsConnected W) (hsub : W ⊆ A ∪ B) (hd : Disjoint W (A ∩ B)) :
    W ⊆ A ∨ W ⊆ B := by
  by_cases h : W ⊆ A
  · exact Or.inl h
  · right
    obtain ⟨x,hx,hxa⟩ := Set.not_subset.mp h
    intro y hy
    by_contra hyb
    obtain ⟨z,hz,ha,hb⟩ := isPreconnected_closed_iff.mp hW.isPreconnected A B
      hA hB hsub ⟨y,hy,(hsub hy).resolve_right hyb⟩ ⟨x,hx,(hsub hx).resolve_left hxa⟩
    exact disjoint_left.mp hd hz ⟨ha,hb⟩

/-- A finite grid intrinsic to a Jordan curve detects every subarc with
endpoint distance at least delta. This does not require the curve to have
finite length. -/
theorem circle_grid {C : Set Plane} (hC : IsJordanCurve C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : Set Plane, M.Finite ∧ ∀ b : Arc, b.carrier ⊆ C →
      δ ≤ dist b.start b.finish → (b.carrier ∩ M).Nonempty := by
  obtain ⟨p,hp,q,hq,hpq⟩ := (Alpha.curve_infinite hC).nontrivial
  obtain ⟨A,B,hA,hB,hU,hI⟩ := (Alpha.jordanCurve_iff_upstream.mp hC).two_arcs hp hq hpq
  obtain ⟨a,ha,_,_⟩ := Alpha.arc_of_upstream hA
  obtain ⟨c,hc,_,_⟩ := Alpha.arc_of_upstream hB
  obtain ⟨M,hM,hm⟩ := arc_grid a δ hδ
  obtain ⟨N,hN,hn⟩ := arc_grid c δ hδ
  refine ⟨{p,q} ∪ (M ∪ N),((finite_singleton q).insert p).union (hM.union hN),?_⟩
  intro b hsub hsize
  by_cases he : (b.carrier ∩ ({p,q} : Set Plane)).Nonempty
  · exact he.mono (inter_subset_inter_right _ subset_union_left)
  have hd : Disjoint b.carrier (A ∩ B) := by
    rw [hI,disjoint_iff_inter_eq_empty]
    exact not_nonempty_iff_eq_empty.mp he
  have hsub' := hsub.trans hU.ge
  rcases side_of_closed hA.isArc.isClosed hB.isArc.isClosed
    (Alpha.arc_upstream b).isArc.isConnected hsub' hd with h | h
  · obtain ⟨x,hx,hm'⟩ := hm b (h.trans ha.ge) hsize
    exact ⟨x,hx,Or.inr (Or.inl hm')⟩
  · obtain ⟨x,hx,hn'⟩ := hn b (h.trans hc.ge) hsize
    exact ⟨x,hx,Or.inr (Or.inr hn')⟩

/-- Long segments contain two distinct grid points: choose disjoint first
and last thirds of a segment. Uniform continuity of the whole circle now
yields a *global* finite-carrier result, not just finiteness within one
preassigned chart. -/
theorem long_contains_grid_pair {C : Set Plane} (hC : IsJordanCurve C)
    (δ : ℝ) (hδ : 0 < δ) : ∃ M : Set Plane, M.Finite ∧
      ∀ u v : Plane, segment ℝ u v ⊆ C → δ ≤ dist u v →
      ∃ p ∈ M, ∃ q ∈ M, p ∈ segment ℝ u v ∧ q ∈ segment ℝ u v ∧ p ≠ q := by
  obtain ⟨M,hM,hm⟩ := circle_grid hC (δ/3) (by positivity)
  refine ⟨M,hM,?_⟩
  intro u v hsub hd
  have huv : u ≠ v := by intro he; rw [he,dist_self] at hd; linarith
  let L : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap u v
  have hInj : Injective L := AffineMap.lineMap_injective ℝ huv
  have hseg {l r : ℝ} (hlr : l ≤ r) : segment ℝ (L l) (L r) = L '' Icc l r := by
    rw [← segment_eq_Icc hlr, image_segment]
  have hunit : segment ℝ u v = L '' Icc 0 1 := segment_eq_image_lineMap ℝ _ _
  have sub_seg {l r : ℝ} (hlr : l ≤ r) (hl : 0 ≤ l) (hr : r ≤ 1) :
      segment ℝ (L l) (L r) ⊆ segment ℝ u v := by
    rw [hseg hlr,hunit]; exact image_mono (Icc_subset_Icc hl hr)
  have small {l r : ℝ} (hlr : l < r) (hl : 0 ≤ l) (hr : r ≤ 1) (hstep : r-l=1/3) :
      (segment ℝ (L l) (L r) ∩ M).Nonempty := by
    let arc := Beta.segmentArc (L l) (L r) (hInj.ne hlr.ne)
    have hae : arc.carrier = segment ℝ (L l) (L r) := Beta.segmentArc_carrier _ _ _
    have hs : δ/3 ≤ dist arc.start arc.finish := by
      rw [show arc.start = L l from Beta.segmentArc_start _ _ _,
        show arc.finish = L r from Beta.segmentArc_finish _ _ _]
      rw [show dist (L l) (L r) = dist l r * dist u v from dist_lineMap_lineMap _ _ _ _,
        Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlr.le)]
      rw [show -(l-r) = (1:ℝ)/3 by linarith]
      linarith
    exact (by rw [← hae]; exact hm arc (hae.le.trans ((sub_seg hlr.le hl hr).trans hsub)) hs)
  obtain ⟨p,hp,hpM⟩ := small (l:=0) (r:=1/3) (by norm_num) le_rfl (by norm_num) (by norm_num)
  obtain ⟨q,hq,hqM⟩ := small (l:=2/3) (r:=1) (by norm_num) (by norm_num) le_rfl (by norm_num)
  refine ⟨p,hpM,q,hqM,sub_seg (l:=0) (r:=1/3) (by norm_num) (by norm_num) (by norm_num) hp,
    sub_seg (l:=2/3) (r:=1) (by norm_num) (by norm_num) (by norm_num) hq,?_⟩
  rw [hseg (by norm_num : (0:ℝ) ≤ 1/3)] at hp
  rw [hseg (by norm_num : (2:ℝ)/3 ≤ 1)] at hq
  rintro rfl
  obtain ⟨s,hs,he⟩ := hp
  obtain ⟨t,ht,he'⟩ := hq
  have := hInj (he.trans he'.symm)
  linarith [hs.2,ht.1]

theorem finite_long_maximal {C : Set Plane} (hC : IsJordanCurve C) (δ : ℝ) (hδ : 0 < δ) :
    {A : Set Plane | MaximalIn C A ∧ ∃ u v, A = segment ℝ u v ∧ δ ≤ dist u v}.Finite := by
  obtain ⟨M,hM,hgrid⟩ := long_contains_grid_pair hC δ hδ
  let W := {A : Set Plane | MaximalIn C A ∧ ∃ u v, A = segment ℝ u v ∧ δ ≤ dist u v}
  have hpair (A : W) : ∃ p ∈ M, ∃ q ∈ M, p ∈ A.1 ∧ q ∈ A.1 ∧ p ≠ q := by
    obtain ⟨u,v,he,hd⟩ := A.2.2
    simpa only [← he] using hgrid u v (he.ge.trans A.2.1.2.1) hd
  choose p hp q hq hpa hqa hpq using hpair
  let key : W → ↥M × ↥M := fun A => (⟨p A,hp A⟩,⟨q A,hq A⟩)
  have hInj : Function.Injective key := by
    intro A D he
    have he1 : p A = p D := congrArg (fun z : ↥M × ↥M => (z.1 : Plane)) he
    have he2 : q A = q D := congrArg (fun z : ↥M × ↥M => (z.2 : Plane)) he
    exact Subtype.ext (A.2.1.eq_of_shared (curve_compact hC) D.2.1 (hpq A) (hpa A)
      (hqa A) (he1 ▸ hpa D) (he2 ▸ hqa D))
  letI : Finite ↥M := hM
  exact Finite.of_injective key hInj

#print axioms extends_maximally
#print axioms finite_long_maximal

/-- A positive subarc in a chart which contains its first endpoint contains
an entire initial parameter interval. -/
theorem chart_initial_interval (a b : Arc) (hba : b.carrier ⊆ a.carrier)
    (hp : a.start ∈ b.carrier) :
    ∃ t : ArcParameter, Beta.parameterZero < t ∧
      ∀ s : ArcParameter, s ≤ t → a.point s ∈ b.carrier := by
  obtain ⟨l,r,hlr,he⟩ := Beta.arc_interval_of_containment a b hba
  obtain ⟨v,hv,hv'⟩ := he.le hp
  have hz : v = Beta.parameterZero := a.injective hv'
  rw [hz] at hv
  have hl : l = Beta.parameterZero := le_antisymm hv.1 (Beta.parameterZero_le _)
  exact ⟨r,hl ▸ hlr, fun s hs => he.ge ⟨s,⟨hl ▸ Beta.parameterZero_le _,hs⟩,rfl⟩⟩

def HasArm (a : Arc) (A : Set Plane) : Prop :=
  ∃ b : Arc, b.carrier ⊆ A ∧ b.carrier ⊆ a.carrier ∧ a.start ∈ b.carrier

theorem same_chart_arms {C A D : Set Plane} (hc : IsCompact C)
    (hA : MaximalIn C A) (hD : MaximalIn C D) (a : Arc)
    (ha : HasArm a A) (hd : HasArm a D) : A = D := by
  obtain ⟨b,hs,hb,hp⟩ := ha
  obtain ⟨d,ht,hd,hq⟩ := hd
  obtain ⟨r,hr,hr'⟩ := chart_initial_interval a b hb hp
  obtain ⟨t,ht',ht''⟩ := chart_initial_interval a d hd hq
  have hh : a.start ≠ a.point (min r t) :=
    a.injective.ne (show Beta.parameterZero ≠ min r t from (lt_min hr ht').ne)
  exact hA.eq_of_shared hc hD hh (hs hp) (hs (hr' _ (min_le_left _ _)))
    (ht hq) (ht (ht'' _ (min_le_right _ _)))

theorem arc_subset_of_open_subset_closed (a : Arc) {K : Set Plane} (hK : IsClosed K)
    (h : a.carrier \ {a.start,a.finish} ⊆ K) : a.carrier ⊆ K := by
  have ha := Alpha.arc_upstream a
  have hc := closure_minimal h hK
  intro x hx
  by_cases hs : x = a.start
  · exact hs ▸ hc ha.left_mem_closure_diff
  by_cases he : x = a.finish
  · exact he ▸ hc ha.right_mem_closure_diff
  exact h ⟨hx,by simpa only [mem_insert_iff,mem_singleton_iff,not_or] using And.intro hs he⟩

/-- At most two distinct maximal straight carriers can contain any marked
point on a Jordan curve. The two choices are the actual two circle arms;
a topological local tangent is not assumed. -/
theorem maximal_at_embeds_bool {C : Set Plane} (hC : IsJordanCurve C) (p : Plane) :
    Nonempty (↥{A : Set Plane | MaximalIn C A ∧ p ∈ A} ↪ Bool) := by
  let W := {A : Set Plane | MaximalIn C A ∧ p ∈ A}
  by_cases hWC : p ∈ C
  · obtain ⟨u,hu,v,hv,huv⟩ := (Alpha.curve_infinite hC).nontrivial
    have hq : ∃ q ∈ C, p ≠ q := by
      by_cases hh : p = u
      · exact ⟨v,hv,hh ▸ huv⟩
      · exact ⟨u,hu,hh⟩
    obtain ⟨q,hq,hpq⟩ := hq
    obtain ⟨A,B,hA,hB,hU,hI⟩ := (Alpha.jordanCurve_iff_upstream.mp hC).two_arcs hWC hq hpq
    obtain ⟨a,ha,ha0,_⟩ := Alpha.arc_of_upstream hA
    obtain ⟨b,hb,hb0,_⟩ := Alpha.arc_of_upstream hB
    have hclass (S : W) : HasArm a S.1 ∨ HasArm b S.1 := by
      have hs := S.2.1
      have hp := S.2.2
      obtain ⟨v,w,hvw,he⟩ := hs.1
      have hnon : ∃ z ∈ S.1, p ≠ z := by
        by_cases h : p = v
        · exact ⟨w,he.ge (right_mem_segment ℝ v w),h ▸ hvw⟩
        · exact ⟨v,he.ge (left_mem_segment ℝ v w),h⟩
      have hz : ∃ z ∈ S.1, p ≠ z ∧ (q = z ∨ q ∉ S.1) := by
        by_cases h : q ∈ S.1
        · exact ⟨q,h,hpq,Or.inl rfl⟩
        · obtain ⟨z,hz,hpz⟩ := hnon
          exact ⟨z,hz,hpz,Or.inr h⟩
      obtain ⟨z,hz,hpz,hqz⟩ := hz
      let d := Beta.segmentArc p z hpz
      have hd : d.carrier ⊆ S.1 := by rw [show d.carrier = segment ℝ p z from
        Beta.segmentArc_carrier _ _ _]; exact hs.convex.segment_subset hp hz
      have hd0 : d.start = p := Beta.segmentArc_start _ _ _
      have hd1 : d.finish = z := Beta.segmentArc_finish _ _ _
      have hsub : d.carrier \ {d.start,d.finish} ⊆ A ∪ B :=
        sdiff_subset.trans (hd.trans (hs.2.1.trans hU.ge))
      have hmiss : Disjoint (d.carrier \ {d.start,d.finish}) (A ∩ B) := by
        rw [hI,disjoint_left]
        rintro x ⟨hx,hn⟩ (hxp | hxq)
        · exact hn (mem_insert_iff.mpr (Or.inl (hxp.trans hd0.symm)))
        · have hx' : x = q := mem_singleton_iff.mp hxq
          rcases hqz with h | h
          · exact hn (mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr
              (hx'.trans (h.trans hd1.symm)))))
          · exact h (hx' ▸ hd hx)
      have hp' : p ∈ d.carrier := hd0 ▸ Beta.arcEnd_mem d false
      rcases side_of_closed hA.isArc.isClosed hB.isArc.isClosed (Alpha.arc_upstream d).isConnected_diff
        hsub hmiss with h | h
      · exact Or.inl ⟨d,hd,(arc_subset_of_open_subset_closed d hA.isArc.isClosed h).trans ha.ge,ha0 ▸ hp'⟩
      · exact Or.inr ⟨d,hd,(arc_subset_of_open_subset_closed d hB.isArc.isClosed h).trans hb.ge,hb0 ▸ hp'⟩
    let key : W → Bool := fun S => if HasArm a S.1 then true else false
    refine ⟨⟨key,?_⟩⟩
    intro S R he
    by_cases hS : HasArm a S.1 <;> by_cases hR : HasArm a R.1
    · exact Subtype.ext (same_chart_arms (curve_compact hC) S.2.1 R.2.1 a hS hR)
    · simp [key,hS,hR] at he
    · simp [key,hS,hR] at he
    · exact Subtype.ext (same_chart_arms (curve_compact hC) S.2.1 R.2.1 b
        ((hclass S).resolve_left hS) ((hclass R).resolve_left hR))
  · exact ⟨⟨fun S : W => (hWC (S.2.1.2.1 S.2.2)).elim,
      fun S _ _ => (hWC (S.2.1.2.1 S.2.2)).elim⟩⟩

theorem finite_marked_maximal {C : Set Plane} (hC : IsJordanCurve C)
    (M : Set Plane) (hM : M.Finite) :
    {A : Set Plane | MaximalIn C A ∧ (A ∩ M).Nonempty}.Finite := by
  have hat (p : Plane) : {A : Set Plane | MaximalIn C A ∧ p ∈ A}.Finite :=
    Finite.of_injective _ (maximal_at_embeds_bool hC p).some.injective
  refine (hM.biUnion (fun p _ => hat p)).subset ?_
  rintro A ⟨hA,p,hp,hpM⟩
  exact mem_iUnion₂.mpr ⟨p,hpM,hA,hp⟩

theorem diam_segment_eq (u v : Plane) : Metric.diam (segment ℝ u v) = dist u v := by
  have hc : IsCompact (segment ℝ u v) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (dist_nonneg : 0 ≤ dist u v) ?_)
    (Metric.dist_le_diam_of_mem hc.isBounded (left_mem_segment _ _ _) (right_mem_segment _ _ _))
  rw [segment_eq_image_lineMap]
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
  rw [dist_lineMap_lineMap,Real.dist_eq]
  have hd : |s - t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩
  simpa using mul_le_mul_of_nonneg_right hd (dist_nonneg : 0 ≤ dist u v)

/-- Length selection is on the *whole finite family of owner circles*,
not per-circle length selection. A carrier can be selected only because a
different circle has a marked carrier of the same length. -/
theorem finite_selected_lengths {ι : Type*} [Finite ι] (C M : ι → Set Plane)
    (hC : ∀ i, IsJordanCurve (C i)) (hM : ∀ i, (M i).Finite) :
    ∃ L : Set ℝ, L.Finite ∧
      (∀ l, l ∈ L ↔ ∃ i, ∃ A, MaximalIn (C i) A ∧ (A ∩ M i).Nonempty ∧ Metric.diam A = l) ∧
      ∀ j, {A : Set Plane | MaximalIn (C j) A ∧ Metric.diam A ∈ L}.Finite := by
  let G (i : ι) := {A : Set Plane | MaximalIn (C i) A ∧ (A ∩ M i).Nonempty}
  let L := ⋃ i, Metric.diam '' G i
  have hL : L.Finite := finite_iUnion fun i => (finite_marked_maximal (hC i) _ (hM i)).image _
  have hm (l : ℝ) : l ∈ L ↔
      ∃ i, ∃ A, MaximalIn (C i) A ∧ (A ∩ M i).Nonempty ∧ Metric.diam A = l := by
    simp only [L,G,mem_iUnion,mem_image,mem_setOf_eq]
    constructor
    · rintro ⟨i,A,⟨ha,hb⟩,h⟩
      exact ⟨i,A,ha,hb,h⟩
    · rintro ⟨i,A,ha,hb,h⟩
      exact ⟨i,A,⟨ha,hb⟩,h⟩
  refine ⟨L,hL,hm,?_⟩
  intro j
  have hpos (l : ℝ) (hl : l ∈ L) : 0 < l := by
    obtain ⟨i,A,ha,_,rfl⟩ := (hm l).mp hl
    obtain ⟨u,v,hne,rfl⟩ := ha.1
    rw [diam_segment_eq]
    exact dist_pos.mpr hne
  refine (hL.biUnion (fun l hl => finite_long_maximal (hC j) l (hpos l hl))).subset ?_
  rintro A ⟨hA,hℓ⟩
  obtain ⟨u,v,_,he⟩ := hA.1
  exact mem_iUnion₂.mpr ⟨Metric.diam A,hℓ,hA,u,v,he,by rw [he,diam_segment_eq]⟩

#print axioms maximal_at_embeds_bool
#print axioms finite_selected_lengths

end RegularPolygonJordan.Straight
-- END StraightCarriers

-- START CarrierMatch
/-! # Local continuity of actual maximal carrier matching

When two distinct closed Jordan pieces agree locally along their two-owner
seam, overlapping maximal collinear segments can differ only if their common
part contains a true multisite. The component argument also handles endpoints.
-/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Straight
open Set CurvedDudeney Function
open scoped Classical

/-- Exact parametrization of the greatest straight segment along the line of
a positive common chord; both endpoints are actual points of the frontier. -/
theorem carrier_line_component {C A : Set Plane} (hC : IsCompact C)
    (hA : MaximalIn C A) {p q : Plane} (hn : p ≠ q) (hp : p ∈ A) (hq : q ∈ A) :
    let L : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p q
    A = L '' connectedComponentIn ((L : ℝ → Plane) ⁻¹' C) 0 := by
  let L : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p q
  let T := (L : ℝ → Plane) ⁻¹' C
  have hL : Injective L := AffineMap.lineMap_injective ℝ hn
  have hpq := hA.convex.segment_subset hp hq
  obtain ⟨l,r,hl,hr,hcc⟩ := Beta.line_component_interval C hC p q hn (hpq.trans hA.2.1)
  change connectedComponentIn T 0 = Icc l r at hcc
  have hu : L '' connectedComponentIn T 0 = segment ℝ (L l) (L r) := by
    rw [hcc, ← segment_eq_Icc (show l ≤ r by linarith), image_segment]
  have hinc : A ⊆ L '' connectedComponentIn T 0 := by
    obtain ⟨a,b,_,hab⟩ := hA.1
    have hap : p ∈ segment ℝ a b := hab.le hp
    have haq : q ∈ segment ℝ a b := hab.le hq
    rw [segment_eq_image_lineMap] at hap haq
    obtain ⟨s,_,hs⟩ := hap
    obtain ⟨t,_,ht⟩ := haq
    have hst : s ≠ t := by intro he; exact hn (hs.symm.trans (he ▸ ht))
    let u := (0-s)/(t-s)
    let v := (1-s)/(t-s)
    have hau : L u = a := (Beta.line_reparam a b p q s t hs ht hst 0).trans (by simp)
    have hbv : L v = b := (Beta.line_reparam a b p q s t hs ht hst 1).trans (by simp)
    have he : A = L '' segment ℝ u v := by rw [image_segment,hau,hbv,hab]
    have hst' : segment ℝ u v ⊆ T := by
      intro z hz
      exact hA.2.1 (he.ge ⟨z,hz,rfl⟩)
    have h0 : (0 : ℝ) ∈ segment ℝ u v := by
      obtain ⟨z,hz,hzp⟩ := he.le hp
      have hz0 : z = 0 := hL (hzp.trans (by simp [L]))
      exact hz0 ▸ hz
    rw [he]
    exact image_mono ((convex_segment (𝕜 := ℝ) u v).isPreconnected.subset_connectedComponentIn h0 hst')
  have hs : L '' connectedComponentIn T 0 ⊆ C := by
    rintro _ ⟨s,hs,rfl⟩
    exact connectedComponentIn_subset T 0 hs
  exact (hA.2.2 (L l) (L r) (hinc.trans hu.le) (hu.ge.trans hs)).symm.trans hu.symm

private theorem line_comps_subset {C D : Set ℝ} (hD : IsClosed D) {p : ℝ}
    (hpc : p ∈ C) (hpd : p ∈ D)
    (h : ∀ z ∈ connectedComponentIn C p, z ∈ connectedComponentIn D p →
      ∃ ε > 0, ∀ y ∈ Metric.ball z ε, y ∈ C → y ∈ D) :
    connectedComponentIn C p ⊆ connectedComponentIn D p := by
  let A := connectedComponentIn C p
  let B := connectedComponentIn D p
  have hB : IsClosed B := by
    change IsClosed (connectedComponentIn D p)
    rw [connectedComponentIn_eq_image hpd]
    exact hD.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hc : IsConnected A := isConnected_connectedComponentIn_iff.mpr hpc
  letI : ConnectedSpace ↥A := isConnected_iff_connectedSpace.mp hc
  let G : Set ↥A := ((↑) : ↥A → ℝ) ⁻¹' B
  have hcG : IsClosed G := hB.preimage continuous_subtype_val
  have hoG : IsOpen G := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨ε,hε,he⟩ := h z z.2 hz
    refine ⟨ε,hε,?_⟩
    let W := A ∩ Metric.ball (z:ℝ) ε
    have hconv : Convex ℝ A := convex_iff_ordConnected.mpr hc.isPreconnected.ordConnected
    have hw : IsPreconnected W := (hconv.inter (convex_ball (z:ℝ) ε)).isPreconnected
    have hwd : W ⊆ D := fun y hy => he y hy.2 (connectedComponentIn_subset C p hy.1)
    have hzW : (z:ℝ) ∈ W := ⟨z.2,Metric.mem_ball_self hε⟩
    have hWB := hw.subset_connectedComponentIn hzW hwd
    have heq := connectedComponentIn_eq (show (z:ℝ) ∈ connectedComponentIn D p from hz)
    intro y hy
    exact heq.ge (hWB ⟨y.2,hy⟩)
  have hne : G.Nonempty := ⟨⟨p,mem_connectedComponentIn hpc⟩,mem_connectedComponentIn hpd⟩
  have hG : G = univ := (show IsClopen G from ⟨hcG,hoG⟩).eq_univ hne
  intro y hy
  have hy' : (⟨y,hy⟩ : ↥A) ∈ G := hG.ge (mem_univ _)
  exact hy'

/-- If two closed ambient sets agree locally at every point shared by
their overlapping candidate carriers, the two maximal carriers coincide. -/
theorem eq_of_local_agreement {C D A B : Set Plane} (hC : IsCompact C) (hD : IsCompact D)
    (hA : MaximalIn C A) (hB : MaximalIn D B) {p q : Plane} (hn : p ≠ q)
    (hp : p ∈ A ∩ B) (hq : q ∈ A ∩ B)
    (hloc : ∀ z ∈ A ∩ B, ∃ U : Set Plane, IsOpen U ∧ z ∈ U ∧ C ∩ U = D ∩ U) :
    A = B := by
  let L : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p q
  let S := (L : ℝ → Plane) ⁻¹' C
  let T := (L : ℝ → Plane) ⁻¹' D
  have hLc : Continuous L := AffineMap.lineMap_continuous
  have heA : A = L '' connectedComponentIn S 0 := carrier_line_component hC hA hn hp.1 hq.1
  have heB : B = L '' connectedComponentIn T 0 := carrier_line_component hD hB hn hp.2 hq.2
  have h0 : (0:ℝ) ∈ S := by change L 0 ∈ C; simpa [L] using hA.2.1 hp.1
  have h1 : (0:ℝ) ∈ T := by change L 0 ∈ D; simpa [L] using hB.2.1 hp.2
  have hloc' (z : ℝ) (hz : z ∈ connectedComponentIn S 0) (hz' : z ∈ connectedComponentIn T 0) :
      ∃ ε > 0, ∀ y ∈ Metric.ball z ε, y ∈ S ↔ y ∈ T := by
    obtain ⟨U,hU,hzU,he⟩ := hloc (L z) ⟨heA.ge ⟨z,hz,rfl⟩,heB.ge ⟨z,hz',rfl⟩⟩
    obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp (hU.preimage hLc) z hzU
    refine ⟨ε,hε,?_⟩
    intro y hy
    exact ⟨fun h => (he.le ⟨h,hsub hy⟩).1,fun h => (he.ge ⟨h,hsub hy⟩).1⟩
  have hST : connectedComponentIn S 0 ⊆ connectedComponentIn T 0 := by
    apply line_comps_subset (hD.isClosed.preimage hLc) h0 h1
    intro z hz hz'
    obtain ⟨ε,he,HH⟩ := hloc' z hz hz'
    exact ⟨ε,he,fun y hy => (HH y hy).mp⟩
  have hTS : connectedComponentIn T 0 ⊆ connectedComponentIn S 0 := by
    apply line_comps_subset (hC.isClosed.preimage hLc) h1 h0
    intro z hz hz'
    obtain ⟨ε,he,HH⟩ := hloc' z hz' hz
    exact ⟨ε,he,fun y hy => (HH y hy).mpr⟩
  rw [heA,heB,subset_antisymm hST hTS]

/-- Genuine geometric dichotomy on a physical seam. Distinct maximal
carriers genuinely share a true multisite, the hypothesis for selection by
marked lengths. There is no finite-length hypothesis on the old frontiers. -/
theorem equal_or_share_site {X : Set Plane} {P : Fin 3 → Set Plane}
    (H : Physical.Partition X P) (T : TwoCuts X P) {i j : Fin 3} (hij : i ≠ j)
    {A B : Set Plane} (ha : MaximalIn (frontier (P i)) A)
    (hb : MaximalIn (frontier (P j)) B) {p q : Plane} (hpq : p ≠ q)
    (hp : p ∈ A ∩ B) (hq : q ∈ A ∩ B) :
    A = B ∨ ∃ s ∈ Physical.sites T, s ∈ A ∩ B := by
  by_cases hs : ∃ s ∈ Physical.sites T, s ∈ A ∩ B
  · exact Or.inr hs
  left
  have hCi : IsJordanCurve (frontier (P i)) := (Alpha.jordanPieceTopology _ (H.jordan i)).2.2.2.2
  have hCj : IsJordanCurve (frontier (P j)) := (Alpha.jordanPieceTopology _ (H.jordan j)).2.2.2.2
  apply eq_of_local_agreement (curve_compact hCi) (curve_compact hCj) ha hb hpq hp hq
  intro x hx
  have hni : x ∉ Physical.sites T := fun hh => hs ⟨x,hh,hx⟩
  have hfi := ha.2.1 hx.1
  have hfj := hb.2.1 hx.2
  have hi := (H.closed i).closure_eq.le (frontier_subset_closure hfi)
  have hj := (H.closed j).closure_eq.le (frontier_subset_closure hfj)
  have hin : x ∈ interior X := by
    by_contra hn
    have hr : x ∈ frontier X := by rw [H.closed_host.frontier_eq]; exact ⟨H.subset_host i hi,hn⟩
    exact hni (Finset.mem_union_left _ ((Physical.mem_rimSites H T x).mpr
      ⟨hr,Physical.two_le_owners hij hi hj⟩))
  have hjust (l : Fin 3) (hl : x ∈ P l) : l = i ∨ l = j := by
    by_contra! H'
    exact hni (Finset.mem_union_right _ ((Physical.mem_innerSites H T x).mpr
      ⟨hin,Physical.three_owners hij H'.1.symm H'.2.symm hi hj hl⟩))
  obtain ⟨U,hU,hxU,_,_,_,he⟩ := H.ordinary hin hij hi hj hjust
  exact ⟨U,hU,hxU,he⟩

#print axioms eq_of_local_agreement
#print axioms equal_or_share_site
end RegularPolygonJordan.Straight
-- END CarrierMatch

-- START Germs
/-! # A genuine straight-through germ has an ambient flat frontier

The initial local straightness conclusion is derived from an arbitrary Jordan
curve containing the *actual* closed segment. It is not a boundary regularity
hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Straight
open CurvedDudeney Set Function
open scoped Classical

private theorem arcOpen_dense (a : Arc) : a.carrier ⊆ closure (Beta.arcOpen a) := by
  have h := Alpha.arc_upstream a
  intro z hz
  by_cases hm : z ∈ ({a.start,a.finish} : Set Plane)
  · rcases mem_insert_iff.mp hm with rfl | hf
    · exact h.left_mem_closure_diff
    · rw [mem_singleton_iff] at hf
      exact hf ▸ h.right_mem_closure_diff
  · exact subset_closure (show z ∈ Beta.arcOpen a from ⟨hz,hm⟩)

/-- Any compact subarc of a Jordan circle has a relatively open interior
in that circle, even if the complement accumulates wildly at its endpoints. -/
theorem arcOpen_in_curve (a : Arc) {C : Set Plane} (hC : IsJordanCurve C)
    (hsub : a.carrier ⊆ C) : ∃ U : Set Plane, IsOpen U ∧ C ∩ U = Beta.arcOpen a := by
  have ha := Alpha.arc_upstream a
  have hp := hsub (Alpha.arc_start_mem a)
  have hq := hsub (Alpha.arc_finish_mem a)
  obtain ⟨A,B,hA,hB,hU,hI⟩ := (Alpha.jordanCurve_iff_upstream.mp hC).two_arcs hp hq
    (Alpha.arc_start_ne_finish a)
  let E : Set Plane := {a.start,a.finish}
  have hW : Beta.arcOpen a ⊆ A ∪ B := fun _ hz => hU.ge (hsub hz.1)
  have hdis : Disjoint (Beta.arcOpen a) (A ∩ B) :=
    disjoint_left.mpr fun _ hz hz' => hz.2 (hI.le hz')
  have use_side (K D : Set Plane) (hK : Schoenflies.IsArcBetween K a.start a.finish)
      (hD : IsClosed D) (hc : K ∪ D = C) (hi : K ∩ D = E)
      (hh : Beta.arcOpen a ⊆ K) : ∃ U : Set Plane, IsOpen U ∧ C ∩ U = Beta.arcOpen a := by
    have hKsub : a.carrier ⊆ K := (arcOpen_dense a).trans (closure_minimal hh hK.isArc.isClosed)
    have heq : a.carrier = K := ha.eq_of_subset_arc hK hK hKsub subset_rfl
    refine ⟨Dᶜ,hD.isOpen_compl,?_⟩
    ext z
    change (z ∈ C ∧ z ∉ D) ↔ z ∈ a.carrier ∧ z ∉ E
    constructor
    · rintro ⟨hz,hn⟩
      exact ⟨heq.ge ((hc.ge hz).resolve_right hn),fun h => hn (hi.ge h).2⟩
    · rintro ⟨hz,hn⟩
      exact ⟨hsub hz,fun hd => hn (hi.le ⟨heq.le hz,hd⟩)⟩
  rcases side_of_closed hA.isArc.isClosed hB.isArc.isClosed ha.isConnected_diff hW hdis with hh|hh
  · exact use_side A B hA hB.isArc.isClosed hU hI hh
  · exact use_side B A hB hA.isArc.isClosed ((union_comm B A).trans hU)
      ((inter_comm B A).trans hI) hh

/-- The straight-through predicate is purely intrinsic actual segment
membership, with a strictly interior occurrence. -/
def Through (C : Set Plane) (x : Plane) : Prop :=
  ∃ p q : Plane, p ≠ q ∧ segment ℝ p q ⊆ C ∧
    x ∈ segment ℝ p q ∧ x ≠ p ∧ x ≠ q

/-- In a genuine ambient neighborhood of a straight-through occurrence, all
points of the Jordan frontier lie on the same Euclidean line. -/
theorem through_axis {C : Set Plane} (hC : IsJordanCurve C) {x : Plane} (H : Through C x) :
    ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧ ∃ v : Plane, v ≠ 0 ∧
      ∀ z ∈ C ∩ U, Schoenflies.Plane.det v (z - x) = 0 := by
  obtain ⟨p,q,hpq,hsub,hx,hxp,hxq⟩ := H
  let a := Beta.segmentArc p q hpq
  have hC' : a.carrier = segment ℝ p q := Beta.segmentArc_carrier _ _ _
  have he : a.start = p := Beta.segmentArc_start _ _ _
  have hf : a.finish = q := Beta.segmentArc_finish _ _ _
  obtain ⟨U,hU,hA⟩ := arcOpen_in_curve a hC (hC'.le.trans hsub)
  have hxo : x ∈ Beta.arcOpen a := by
    refine ⟨hC'.ge hx,?_⟩
    rw [he,hf]
    simpa only [mem_insert_iff,mem_singleton_iff,not_or] using And.intro hxp hxq
  refine ⟨U,hU,(hA.ge hxo).2,q-p,sub_ne_zero.mpr hpq.symm,?_⟩
  intro z hz
  have hz' := hC'.le (hA.le hz).1
  rw [segment_eq_image_lineMap] at hx hz'
  obtain ⟨s,_,hs⟩ := hx
  obtain ⟨t,_,ht⟩ := hz'
  apply (Schoenflies.Plane.det_eq_zero_iff_smul _ _ (sub_ne_zero.mpr hpq.symm)).2
  exact ⟨t-s,by rw [← ht,← hs,AffineMap.lineMap_apply_module',AffineMap.lineMap_apply_module',sub_smul]; abel⟩

#print axioms arcOpen_in_curve
#print axioms through_axis
/-- A straight-through boundary occurrence of a subset of a convex host
cannot be an extreme vertex of that host. Convexity is not even needed
for this formulation of extremality. -/
theorem through_not_extreme {C X : Set Plane} (hCX : C ⊆ X) {x : Plane}
    (h : Through C x) : x ∉ X.extremePoints ℝ := by
  obtain ⟨p,q,_,hs,hx,hxp,hxq⟩ := h
  intro he
  exact hxp (he.2 (hCX (hs (left_mem_segment ℝ p q)))
    (hCX (hs (right_mem_segment ℝ p q)))
    (mem_openSegment_of_ne_left_right hxp.symm hxq.symm hx)).symm

private theorem step_into {U : Set Plane} (hU : IsOpen U) {x : Plane} (hx : x ∈ U)
    (v : Plane) : ∃ t : ℝ, 0 < t ∧ x + t • v ∈ U := by
  let g := fun t : ℝ => x + t • v
  have hc : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ g ⁻¹' U := by simpa only [mem_preimage,g,zero_smul,add_zero] using hx
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp (hU.preimage hc) 0 h0
  refine ⟨δ/2,half_pos hδ,hs ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

private theorem open_off_level {U : Set Plane} (hU : IsOpen U) (hm : U.Nonempty)
    (f : Plane →ₗ[ℝ] ℝ) {v : Plane} (hv : 0 < f v) (c : ℝ) :
    ∃ z ∈ U, f z ≠ c := by
  obtain ⟨z,hz⟩ := hm
  by_cases he : f z = c
  · obtain ⟨t,ht,hz'⟩ := step_into hU hz v
    refine ⟨_,hz',?_⟩
    rw [map_add,map_smul,he,smul_eq_mul]
    linarith [mul_pos ht hv]
  · exact ⟨z,hz,he⟩

/-- The positive side is actually inside, the negative side is actually
outside. Nothing about the shape of other germs is assumed. -/
def HalfGerm (K : Set Plane) (x : Plane) : Prop :=
  ∃ f : Plane →ₗ[ℝ] ℝ, (∃ v : Plane, 0 < f v) ∧ ∃ r > (0:ℝ),
    ∀ z ∈ Metric.ball x r, (f x < f z → z ∈ interior K) ∧ (f z < f x → z ∉ K)

/-- On a straight-through occurrence of a Jordan disk, the disk fills an
entire one-sided open half-ball. This works for any nonrectifiable disk. -/
theorem half_germ_of_through {K : Set Plane} (hK : IsJordanPiece K) {x : Plane}
    (hx : Through (frontier K) x) : HalfGerm K x := by
  have ht := Alpha.jordanPieceTopology _ hK
  obtain ⟨U,hU,hxU,v,hv,hline⟩ := through_axis ht.2.2.2.2 hx
  let f : Plane →ₗ[ℝ] ℝ := {
    toFun := Schoenflies.Plane.det v
    map_add' := Schoenflies.Plane.det_add_right v
    map_smul' := fun t w => Schoenflies.Plane.det_smul_right t v w }
  let w := Schoenflies.Plane.perp v
  have hw : 0 < f w := by
    change 0 < Schoenflies.Plane.det v (Schoenflies.Plane.perp v)
    rw [Schoenflies.Plane.det_perp_self]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hc := ht.1.isClosed
  have hf : x ∈ frontier K := by
    obtain ⟨_,_,_,hsub,hx',_,_⟩ := hx
    exact hsub hx'
  obtain ⟨r,hr,hBU⟩ := Metric.isOpen_iff.mp hU x hxU
  let D := Metric.ball x r
  let P := D ∩ {z | f x < f z}
  let N := D ∩ {z | f z < f x}
  have cls (V : Set Plane) (hV : IsPreconnected V) (hs : V ⊆ D)
      (ho : ∀ z ∈ V, f z ≠ f x) : V ⊆ interior K ∨ V ⊆ Kᶜ := by
    apply hV.subset_or_subset isOpen_interior hc.isOpen_compl
      (disjoint_left.mpr fun _ hi hn => hn (interior_subset hi))
    intro z hz
    by_cases hzK : z ∈ K
    · left
      by_contra hnot
      have hfr : z ∈ frontier K := ⟨subset_closure hzK,hnot⟩
      have he : f (z-x) = 0 := hline z ⟨hfr,hBU (hs hz)⟩
      exact ho z hz (sub_eq_zero.mp (by simpa only [map_sub] using he))
    · exact Or.inr hzK
  have hP := cls P ((convex_ball x r).inter (convex_halfSpace_gt f.isLinear (f x))).isPreconnected
    inter_subset_left (fun _ hz => hz.2.ne')
  have hN := cls N ((convex_ball x r).inter (convex_halfSpace_lt f.isLinear (f x))).isPreconnected
    inter_subset_left (fun _ hz => hz.2.ne)
  have hi : x ∈ closure (interior K) := ht.2.2.2.1.ge (hc.closure_eq.le hf.1)
  have ho : x ∈ closure Kᶜ := (frontier_eq_closure_inter_closure.le hf).2
  have hD : IsOpen D := Metric.isOpen_ball
  have hxD : x ∈ D := Metric.mem_ball_self hr
  obtain ⟨zi,⟨ziD,ziK⟩,ziN⟩ := open_off_level (hD.inter isOpen_interior)
    (mem_closure_iff.mp hi D hD hxD) f hw (f x)
  obtain ⟨zo,⟨zoD,zoK⟩,zoN⟩ := open_off_level (hD.inter hc.isOpen_compl)
    (mem_closure_iff.mp ho D hD hxD) f hw (f x)
  rcases hP with hp | hp <;> rcases hN with hn | hn
  · rcases lt_or_gt_of_ne zoN with hl | hg
    · exact (zoK (interior_subset (hn ⟨zoD,hl⟩))).elim
    · exact (zoK (interior_subset (hp ⟨zoD,hg⟩))).elim
  · exact ⟨f,⟨w,hw⟩,r,hr,fun _ hz => ⟨fun hg => hp ⟨hz,hg⟩,fun hl => hn ⟨hz,hl⟩⟩⟩
  · refine ⟨-f,⟨-w,by simpa using hw⟩,r,hr,?_⟩
    intro z hz
    exact ⟨fun hg => hn ⟨hz,neg_lt_neg_iff.mp hg⟩,fun hl => hp ⟨hz,neg_lt_neg_iff.mp hl⟩⟩
  · rcases lt_or_gt_of_ne ziN with hl | hg
    · exact (hn ⟨ziD,hl⟩ (interior_subset ziK)).elim
    · exact (hp ⟨ziD,hg⟩ (interior_subset ziK)).elim

/-- Disjoint open hemispheres are opposite. This short separation proof
uses no dimension-specific trigonometry. -/
private theorem antipodal (f g : Plane →ₗ[ℝ] ℝ) {w : Plane} (hw : 0 < g w)
    (no : ∀ v : Plane, 0 < f v → 0 < g v → False) (v : Plane) (hf : f v < 0) :
    0 < g v := by
  by_contra hn
  have hg : g v ≤ 0 := le_of_not_gt hn
  rcases hg.lt_or_eq with hlt | he
  · exact no (-v) (by simpa using hf) (by simpa using hlt)
  · let a := (1+|f w|)/(-f v)
    have hh : a * (-f v) = 1 + |f w| := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hf))
    apply no (w + a • (-v))
    · rw [map_add,map_smul,map_neg,smul_eq_mul,hh]
      linarith [neg_abs_le (f w)]
    · simpa [he] using hw

theorem no_two_through_with_third {k : ℕ} {X : Set Plane} {P : Fin k → Set Plane}
    (h : Physical.Partition X P) {x : Plane} {i j l : Fin k} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (hl : x ∈ P l)
    (Hi : Through (frontier (P i)) x) (Hj : Through (frontier (P j)) x) : False := by
  obtain ⟨f,⟨v,hv⟩,r,hr,hf⟩ := half_germ_of_through (h.jordan i) Hi
  obtain ⟨g,⟨w,hw⟩,s,hs,hg⟩ := half_germ_of_through (h.jordan j) Hj
  let D := Metric.ball x (min r s)
  have ho : IsOpen D := Metric.isOpen_ball
  have hxD : x ∈ D := Metric.mem_ball_self (lt_min hr hs)
  have Di : D ⊆ Metric.ball x r := Metric.ball_subset_ball (min_le_left _ _)
  have Dj : D ⊆ Metric.ball x s := Metric.ball_subset_ball (min_le_right _ _)
  have no (u : Plane) (hu : 0 < f u) (hu' : 0 < g u) : False := by
    obtain ⟨t,ht,hD⟩ := step_into ho hxD u
    have hz : f x < f (x+t•u) := by simpa only [map_add,map_smul,smul_eq_mul,lt_add_iff_pos_right] using mul_pos ht hu
    have hz' : g x < g (x+t•u) := by simpa only [map_add,map_smul,smul_eq_mul,lt_add_iff_pos_right] using mul_pos ht hu'
    exact disjoint_left.mp (h.disj hij) ((hf _ (Di hD)).1 hz) ((hg _ (Dj hD)).1 hz')
  have hcl : x ∈ closure (interior (P l)) := (Alpha.jordanPieceTopology _ (h.jordan l)).2.2.2.1.ge hl
  obtain ⟨z,⟨hzD,hzl⟩,hne⟩ := open_off_level (ho.inter isOpen_interior)
    (mem_closure_iff.mp hcl D ho hxD) f hv (f x)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hneg : f (z-x) < 0 := by simpa only [map_sub,sub_neg] using hlt
    have hp := antipodal f g hw no (z-x) hneg
    have hpos : g x < g z := by simpa only [map_sub,sub_pos] using hp
    exact disjoint_left.mp (h.disj hjl) ((hg _ (Dj hzD)).1 hpos) hzl
  · exact disjoint_left.mp (h.disj hil) ((hf _ (Di hzD)).1 hgt) hzl

/-- At any boundary of any convex host, if another material is present,
no real straight-through carrier is possible. We do not ask whether the
host boundary here is a flat side, a smooth arc, or a polygonal corner. -/
theorem no_through_rim_contact {k : ℕ} {X : Set Plane} {P : Fin k → Set Plane}
    (h : Physical.Partition X P) (hc : Convex ℝ X) {x : Plane} (hx : x ∈ frontier X)
    {i j : Fin k} (hij : i ≠ j) (hj : x ∈ P j)
    (H : Through (frontier (P i)) x) : False := by
  obtain ⟨f,⟨v,hv⟩,r,hr,hf⟩ := half_germ_of_through (h.jordan i) H
  let D := Metric.ball x r
  have hD : IsOpen D := Metric.isOpen_ball
  have hxD : x ∈ D := Metric.mem_ball_self hr
  have hcl : x ∈ closure (interior (P j)) := (Alpha.jordanPieceTopology _ (h.jordan j)).2.2.2.1.ge hj
  obtain ⟨z,⟨hzD,hzj⟩,hne⟩ := open_off_level (hD.inter isOpen_interior)
    (mem_closure_iff.mp hcl D hD hxD) f hv (f x)
  have hl : f z < f x := lt_of_not_ge (fun hge => disjoint_left.mp (h.disj hij)
    ((hf z hzD).1 (lt_of_le_of_ne hge hne.symm)) hzj)
  obtain ⟨t,ht,hyD⟩ := step_into hD hxD (x-z)
  let y := x + t • (x-z)
  have hy : f x < f y := by
    change f x < f (x+t•(x-z))
    rw [map_add,map_smul,map_sub,smul_eq_mul,lt_add_iff_pos_right]
    exact mul_pos ht (sub_pos.mpr hl)
  have hyX := interior_mono (h.subset_host i) ((hf y hyD).1 hy)
  have hzX := interior_mono (h.subset_host j) hzj
  apply hx.2
  apply hc.interior.segment_subset hzX hyX
  rw [segment_eq_image_lineMap]
  have ht' : (0:ℝ) < 1+t := by linarith
  refine ⟨1/(1+t),⟨by positivity,(div_le_one ht').mpr (by linarith)⟩,?_⟩
  have hyz : y-z = (1+t) • (x-z) := by dsimp [y]; rw [add_smul,one_smul]; abel
  rw [AffineMap.lineMap_apply_module',hyz,smul_smul,div_mul_cancel₀ _ ht'.ne',one_smul]
  abel

#print axioms through_not_extreme
#print axioms half_germ_of_through
#print axioms no_two_through_with_third
#print axioms no_through_rim_contact

end RegularPolygonJordan.Straight
-- END Germs

-- START SelectedMatch
/-! # Selection survives genuine physical matches, even at carrier endpoints

This file distinguishes membership of a closed maximal carrier from a
straight-through occurrence in its interior. Both invariances are derived
from the local equality of the physical owner frontiers. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Straight
open Set CurvedDudeney Function
open scoped Classical

def SelectedAt (C : Set Plane) (L : Set ℝ) (x : Plane) : Prop :=
  ∃ A, MaximalIn C A ∧ Metric.diam A ∈ L ∧ x ∈ A

def SelectedThrough (C : Set Plane) (L : Set ℝ) (x : Plane) : Prop :=
  ∃ A, MaximalIn C A ∧ Metric.diam A ∈ L ∧ Through A x

theorem Through.mono {A B : Set Plane} {x : Plane} (h : Through A x) (hab : A ⊆ B) :
    Through B x := by
  obtain ⟨p,q,hn,hs,hx,hl,hr⟩ := h
  exact ⟨p,q,hn,hs.trans hab,hx,hl,hr⟩

/-- The *two-sided* interior germ remains two-sided after restriction
to an arbitrary ambient neighborhood. -/
theorem Through.within {A U : Set Plane} {x : Plane} (H : Through A x)
    (hU : IsOpen U) (hxU : x ∈ U) : Through (A ∩ U) x := by
  obtain ⟨p,q,hn,hs,hx,hxp,hxq⟩ := H
  let l : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p q
  have inj : Injective l := AffineMap.lineMap_injective ℝ hn
  have hseg : segment ℝ p q = l '' Icc 0 1 := segment_eq_image_lineMap _ _ _
  obtain ⟨s,h01,hsx⟩ := hseg.le hx
  have hs0 : 0 < s := by
    by_contra! h
    have h' : s = 0 := le_antisymm h h01.1
    exact hxp (by simpa only [l,h',AffineMap.lineMap_apply_zero] using hsx.symm)
  have hs1 : s < 1 := by
    by_contra! h
    have h' : s = 1 := le_antisymm h01.2 h
    exact hxq (by simpa only [l,h',AffineMap.lineMap_apply_one] using hsx.symm)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (hU.preimage (show Continuous l from
    AffineMap.lineMap_continuous)) s (show l s ∈ U from hsx.symm ▸ hxU)
  let d := min r (min s (1-s)) / 2
  have hd : 0 < d := half_pos (lt_min hr (lt_min hs0 (sub_pos.mpr hs1)))
  have dsmall := half_lt_self (lt_min hr (lt_min hs0 (sub_pos.mpr hs1)))
  have dr : d < r := dsmall.trans_le (min_le_left _ _)
  have ds : d < s := dsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have dt : d < 1-s := dsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlr : s-d < s+d := by linarith
  let E := segment ℝ (l (s-d)) (l (s+d))
  have he : E = l '' Icc (s-d) (s+d) := by
    change segment ℝ (l (s-d)) (l (s+d)) = l '' Icc (s-d) (s+d)
    rw [← segment_eq_Icc hlr.le,image_segment]
  refine ⟨l (s-d),l (s+d),inj.ne hlr.ne,?_,he.ge ⟨s,⟨by linarith,by linarith⟩,hsx⟩,?_,?_⟩
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := he.le hz
    refine ⟨hs (hseg.ge ⟨t,⟨by linarith [ht.1],by linarith [ht.2]⟩,rfl⟩),hball ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  · intro ee
    have := inj (hsx.trans ee)
    linarith
  · intro ee
    have := inj (hsx.trans ee)
    linarith

private theorem seam_neighborhood {X : Set Plane} {P : Fin 3 → Set Plane} (H : Physical.Partition X P)
    (T : TwoCuts X P) {i j : Fin 3} {x : Plane} (hij : i ≠ j) (hi : x ∈ P i) (hj : x ∈ P j)
    (hx : x ∉ Physical.sites T) : ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧
      frontier (P i) ∩ U = frontier (P j) ∩ U := by
  have hI : x ∈ interior X := by
    by_contra hn
    have hr : x ∈ frontier X := ⟨subset_closure (H.subset_host i hi),hn⟩
    exact hx (Finset.mem_union_left _ ((Physical.mem_rimSites H T x).mpr
      ⟨hr,Physical.two_le_owners hij hi hj⟩))
  have only (l : Fin 3) (hl : x ∈ P l) : l = i ∨ l = j := by
    by_contra! hh
    exact hx (Finset.mem_union_right _ ((Physical.mem_innerSites H T x).mpr
      ⟨hI,Physical.three_owners hij hh.1.symm hh.2.symm hi hj hl⟩))
  obtain ⟨U,ho,hu,_,_,_,he⟩ := H.ordinary hI hij hi hj only
  exact ⟨U,ho,hu,he⟩

def CoversMarkedLengths {X : Set Plane} {P : Fin 3 → Set Plane} (T : TwoCuts X P)
    (L : Set ℝ) : Prop := ∀ (i : Fin 3) (A : Set Plane), MaximalIn (frontier (P i)) A →
    ∀ s ∈ Physical.sites T, s ∈ A → Metric.diam A ∈ L

private theorem transfer_length {X : Set Plane} {P : Fin 3 → Set Plane} (H : Physical.Partition X P)
    (T : TwoCuts X P) {L : Set ℝ} (hm : CoversMarkedLengths T L)
    {i j : Fin 3} (hij : i ≠ j) {A B : Set Plane} (hA : MaximalIn (frontier (P i)) A)
    (hB : MaximalIn (frontier (P j)) B) (hL : Metric.diam A ∈ L)
    {p q : Plane} (hn : p ≠ q) (hp : p ∈ A ∩ B) (hq : q ∈ A ∩ B) : Metric.diam B ∈ L := by
  rcases equal_or_share_site H T hij hA hB hn hp hq with hab | ⟨s,hs,hs'⟩
  · exact hab ▸ hL
  · exact hm j B hB s hs hs'.2

theorem selected_at_transfer {X : Set Plane} {P : Fin 3 → Set Plane} (H : Physical.Partition X P)
    (T : TwoCuts X P) {L : Set ℝ} (hm : CoversMarkedLengths T L)
    {i j : Fin 3} {x : Plane} (hij : i ≠ j) (hi : x ∈ P i) (hj : x ∈ P j)
    (hx : x ∉ Physical.sites T) (HH : SelectedAt (frontier (P i)) L x) :
    SelectedAt (frontier (P j)) L x := by
  obtain ⟨A,hA,hL,hxA⟩ := HH
  obtain ⟨p,q,hn,he⟩ := hA.1
  have hsome : ∃ z ∈ A, x ≠ z := by
    by_cases h : x = p
    · exact ⟨q,he.ge (right_mem_segment _ _ _),h ▸ hn⟩
    · exact ⟨p,he.ge (left_mem_segment _ _ _),h⟩
  obtain ⟨z,hz,hxz⟩ := hsome
  obtain ⟨U,hU,hxU,heU⟩ := seam_neighborhood H T hij hi hj hx
  obtain ⟨w,hw,hs⟩ := Beta.short_segment U hU x z hxU hxz
  have hAd : segment ℝ x w ⊆ A := fun _ hv => hA.convex.segment_subset hxA hz (hs hv).1
  have hBd : segment ℝ x w ⊆ frontier (P j) := fun _ hv => (heU.le ⟨hA.2.1 (hAd hv),(hs hv).2⟩).1
  have hc := curve_compact (Alpha.jordanPieceTopology _ (H.jordan j)).2.2.2.2
  obtain ⟨B,hB,hAB⟩ := extends_maximally hc hw hBd
  have hxB := hAB (left_mem_segment ℝ x w)
  exact ⟨B,hB,transfer_length H T hm hij hA hB hL hw ⟨hxA,hxB⟩
    ⟨hAd (right_mem_segment _ _ _),hAB (right_mem_segment _ _ _)⟩,hxB⟩

theorem selected_through_transfer {X : Set Plane} {P : Fin 3 → Set Plane} (H : Physical.Partition X P)
    (T : TwoCuts X P) {L : Set ℝ} (hm : CoversMarkedLengths T L)
    {i j : Fin 3} {x : Plane} (hij : i ≠ j) (hi : x ∈ P i) (hj : x ∈ P j)
    (hx : x ∉ Physical.sites T) (HH : SelectedThrough (frontier (P i)) L x) :
    SelectedThrough (frontier (P j)) L x := by
  obtain ⟨A,hA,hL,hxA⟩ := HH
  obtain ⟨U,hU,hxU,heU⟩ := seam_neighborhood H T hij hi hj hx
  obtain ⟨p,q,hn,hsmall,hxseg,hxp,hxq⟩ := hxA.within hU hxU
  have hBd : segment ℝ p q ⊆ frontier (P j) :=
    fun _ hz => (heU.le ⟨hA.2.1 (hsmall hz).1,(hsmall hz).2⟩).1
  have hc := curve_compact (Alpha.jordanPieceTopology _ (H.jordan j)).2.2.2.2
  obtain ⟨B,hB,hAB⟩ := extends_maximally hc hn hBd
  exact ⟨B,hB,transfer_length H T hm hij hA hB hL hn
    ⟨(hsmall (left_mem_segment _ _ _)).1,hAB (left_mem_segment _ _ _)⟩
    ⟨(hsmall (right_mem_segment _ _ _)).1,hAB (right_mem_segment _ _ _)⟩,
    p,q,hn,hAB,hxseg,hxp,hxq⟩

#print axioms selected_at_transfer
#print axioms selected_through_transfer
/-- Conjugation by an actual (possibly reversing) plane isometry sends
maximal straight carriers to maximal straight carriers. -/
theorem MaximalIn.image {C A : Set Plane} (h : MaximalIn C A) (g : Plane ≃ᵢ Plane) :
    MaximalIn (g '' C) (g '' A) := by
  obtain ⟨p,q,hpq,he⟩ := h.1
  have back (Z : Set Plane) : g.symm '' (g '' Z) = Z := g.toEquiv.symm_image_image Z
  have forth (Z : Set Plane) : g '' (g.symm '' Z) = Z := g.toEquiv.image_symm_image Z
  refine ⟨⟨g p,g q,g.injective.ne hpq,by rw [he,Beta.isometry_segment]⟩,image_mono h.2.1,?_⟩
  intro u v hsub hinc
  have hg := Beta.isometry_segment g.symm u v
  have h1 : A ⊆ segment ℝ (g.symm u) (g.symm v) :=
    (back A).ge.trans ((image_mono hsub).trans hg.le)
  have h2 : segment ℝ (g.symm u) (g.symm v) ⊆ C :=
    hg.ge.trans ((image_mono hinc).trans (back C).le)
  exact (forth _).symm.trans (congrArg (fun Z : Set Plane => g '' Z) (hg.trans (h.2.2 _ _ h1 h2)))

theorem Through.image {A : Set Plane} {x : Plane} (h : Through A x) (g : Plane ≃ᵢ Plane) :
    Through (g '' A) (g x) := by
  obtain ⟨p,q,hn,hs,hx,hxp,hxq⟩ := h
  have he := Beta.isometry_segment g p q
  exact ⟨g p,g q,g.injective.ne hn,he.ge.trans (image_mono hs),he.le ⟨x,hx,rfl⟩,
    g.injective.ne hxp,g.injective.ne hxq⟩

theorem selected_transport (g : Plane ≃ᵢ Plane) (C : Set Plane) (L : Set ℝ) (x : Plane) :
    (SelectedAt C L x ↔ SelectedAt (g '' C) L (g x)) ∧
    (SelectedThrough C L x ↔ SelectedThrough (g '' C) L (g x)) := by
  have fwd {D : Set Plane} {u : Plane} (k : Plane ≃ᵢ Plane) :
      (SelectedAt D L u → SelectedAt (k '' D) L (k u)) ∧
      (SelectedThrough D L u → SelectedThrough (k '' D) L (k u)) := by
    constructor
    · rintro ⟨A,hA,hL,hx⟩
      exact ⟨k '' A,hA.image k,by simpa only [k.diam_image] using hL,⟨u,hx,rfl⟩⟩
    · rintro ⟨A,hA,hL,hx⟩
      exact ⟨k '' A,hA.image k,by simpa only [k.diam_image] using hL,hx.image k⟩
  have back : g.symm '' (g '' C) = C := g.toEquiv.symm_image_image C
  refine ⟨⟨(fwd g).1,fun h => ?_⟩,⟨(fwd g).2,fun h => ?_⟩⟩
  · simpa only [back,g.symm_apply_apply] using (fwd g.symm).1 h
  · simpa only [back,g.symm_apply_apply] using (fwd g.symm).2 h

/-- The finite selected family on a single placement includes all
true-site-touching maximal carriers, and closed/through membership is
invariant at every actual ordinary contact. -/
def HostSelection {X : Set Plane} {P : Fin 3 → Set Plane} (T : TwoCuts X P) (L : Set ℝ) : Prop :=
  (∀ i, {A : Set Plane | MaximalIn (frontier (P i)) A ∧ Metric.diam A ∈ L}.Finite) ∧
  CoversMarkedLengths T L ∧ ∀ i j : Fin 3, i ≠ j → ∀ x ∈ P i, x ∈ P j → x ∉ Physical.sites T →
    (SelectedAt (frontier (P i)) L x ↔ SelectedAt (frontier (P j)) L x) ∧
    (SelectedThrough (frontier (P i)) L x ↔ SelectedThrough (frontier (P j)) L x)

private theorem mk_host_selection {X : Set Plane} {P : Fin 3 → Set Plane} (H : Physical.Partition X P)
    (T : TwoCuts X P) (L : Set ℝ)
    (hf : ∀ i, {A : Set Plane | MaximalIn (frontier (P i)) A ∧ Metric.diam A ∈ L}.Finite)
    (hm : CoversMarkedLengths T L) : HostSelection T L := by
  refine ⟨hf,hm,?_⟩
  intro i j hij x hi hj hx
  exact ⟨⟨selected_at_transfer H T hm hij hi hj hx,selected_at_transfer H T hm hij.symm hj hi hx⟩,
    ⟨selected_through_transfer H T hm hij hi hj hx,selected_through_transfer H T hm hij.symm hj hi hx⟩⟩

/-- One actual dissection produces one common positive-length pool for the
two placements, their finite straight skeletons, and both ordinary seam
invariances; per-owner congruence isometry acts exactly on both kinds of
membership. Inputs are the original geometric data and optional extra marks,
which can in particular be the original polygon tips. -/
theorem both_actual_selections {X Y : Set Plane} (hx : Convex ℝ X) (hy : Convex ℝ Y)
    (D : Dissection X Y 3) (extraS extraT : Finset Plane) :
    ∃ S : TwoCuts X D.pieces, ∃ T : TwoCuts Y (fun i => D.motion i '' D.pieces i),
      ∃ L : Set ℝ, L.Finite ∧ HostSelection S L ∧ HostSelection T L ∧
        (∀ i A, MaximalIn (frontier (D.pieces i)) A → ∀ z ∈ extraS, z ∈ A → Metric.diam A ∈ L) ∧
        (∀ i A, MaximalIn (frontier (D.motion i '' D.pieces i)) A →
          ∀ z ∈ extraT, z ∈ A → Metric.diam A ∈ L) ∧
        ∀ i x, (SelectedAt (frontier (D.pieces i)) L x ↔
          SelectedAt (frontier (D.motion i '' D.pieces i)) L (D.motion i x)) ∧
          (SelectedThrough (frontier (D.pieces i)) L x ↔
          SelectedThrough (frontier (D.motion i '' D.pieces i)) L (D.motion i x)) := by
  let Q := fun i => D.motion i '' D.pieces i
  let hS : Physical.Partition X D.pieces := ⟨D.jordan,D.sourceCover,D.sourceDisjoint⟩
  let hT : Physical.Partition Y Q := ⟨fun i => Alpha.jordanPiece_image
    (D.motion i).toHomeomorph (D.jordan i),D.targetCover,D.targetDisjoint⟩
  obtain ⟨S⟩ := hS.cuts (hS.jordan_of_convex hx)
  obtain ⟨T⟩ := hT.cuts (hT.jordan_of_convex hy)
  let C : Bool × Fin 3 → Set Plane := fun z => if z.1 then frontier (Q z.2) else frontier (D.pieces z.2)
  let M (z : Bool × Fin 3) : Finset Plane := if z.1 then Physical.sites T ∪ extraT else Physical.sites S ∪ extraS
  have hc : ∀ z, IsJordanCurve (C z) := by
    rintro ⟨b,i⟩
    cases b
    · exact (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2
    · exact (Alpha.jordanPieceTopology _ (hT.jordan i)).2.2.2.2
  obtain ⟨L,hL,hmarks,hf⟩ := finite_selected_lengths C (fun z => (M z : Set Plane)) hc
    (fun z => (M z).finite_toSet)
  have add (z : Bool × Fin 3) (A : Set Plane) (ha : MaximalIn (C z) A)
      (p : Plane) (hp : p ∈ M z) (hs : p ∈ A) : Metric.diam A ∈ L :=
    (hmarks _).2 ⟨z,A,ha,⟨p,hs,hp⟩,rfl⟩
  refine ⟨S,T,L,hL,mk_host_selection hS S L (fun i => hf (false,i))
    (fun i A ha p hp hpa => add (false,i) A ha p (Finset.mem_union_left _ hp) hpa),
    mk_host_selection hT T L (fun i => hf (true,i))
    (fun i A ha p hp hpa => add (true,i) A ha p (Finset.mem_union_left _ hp) hpa),
    fun i A ha p hp hpa => add (false,i) A ha p (Finset.mem_union_right _ hp) hpa,
    fun i A ha p hp hpa => add (true,i) A ha p (Finset.mem_union_right _ hp) hpa,?_⟩
  intro i x
  have hh : D.motion i '' frontier (D.pieces i) = frontier (D.motion i '' D.pieces i) :=
    (D.motion i).toHomeomorph.image_frontier _
  simpa only [hh] using selected_transport (D.motion i) (frontier (D.pieces i)) L x

#print axioms both_actual_selections

end RegularPolygonJordan.Straight
-- END SelectedMatch

-- START ActualSingular
/-! # Charging actual through-states to genuine interior triple sites

The point map is injective even before length selection; hence selecting
any finite length pool never increases this local charge. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Straight
open Set CurvedDudeney Function
open scoped Classical

theorem Through.mem {A : Set Plane} {x : Plane} (h : Through A x) : x ∈ A := by
  obtain ⟨_,_,_,hs,hx,_,_⟩ := h
  exact hs hx

/-- If one maximal carrier passes through x, no *other* maximal carrier
can even end at x. We use the actual ambient Jordan subarc chart. -/
theorem unique_maximal_of_through {C A B : Set Plane} (hC : IsJordanCurve C)
    (ha : MaximalIn C A) (hb : MaximalIn C B) {x : Plane} (hxa : Through A x)
    (hxb : x ∈ B) : A = B := by
  obtain ⟨p,q,hpq,hseg,hx,hxp,hxq⟩ := hxa
  let a := Beta.segmentArc p q hpq
  have he : a.carrier = segment ℝ p q := Beta.segmentArc_carrier _ _ _
  obtain ⟨U,hU,hrel⟩ := arcOpen_in_curve a hC (he.le.trans (hseg.trans ha.2.1))
  have hxop : x ∈ Beta.arcOpen a := by
    refine ⟨he.ge hx,?_⟩
    rw [show a.start = p from Beta.segmentArc_start _ _ _,show a.finish = q from Beta.segmentArc_finish _ _ _]
    simpa only [mem_insert_iff,mem_singleton_iff,not_or] using And.intro hxp hxq
  obtain ⟨u,v,huv,hh⟩ := hb.1
  have hmore : ∃ z ∈ B, x ≠ z := by
    by_cases H : x = u
    · exact ⟨v,hh.ge (right_mem_segment _ _ _),H ▸ huv⟩
    · exact ⟨u,hh.ge (left_mem_segment _ _ _),H⟩
  obtain ⟨z,hz,hxz⟩ := hmore
  obtain ⟨t,ht,hsub⟩ := Beta.short_segment U hU x z (hrel.ge hxop).2 hxz
  have ht' := hsub (right_mem_segment ℝ x t)
  have htB := hb.convex.segment_subset hxb hz ht'.1
  exact ha.eq_of_shared (curve_compact hC) hb ht (hseg hx)
    (hseg (he.le (hrel.le ⟨hb.2.1 htB,ht'.2⟩).1)) hxb htB

theorem no_through_rim_root {X : Set Plane} {P : Fin 3 → Set Plane} (h : Physical.Partition X P)
    (hc : Convex ℝ X) (T : TwoCuts X P) {x : Plane} (hx : x ∈ Physical.rimSites T)
    (i : Fin 3) : ¬ Through (frontier (P i)) x := by
  intro H
  obtain ⟨hr,hn⟩ := (Physical.mem_rimSites h T x).mp hx
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hn
  by_cases hi : a = i
  · exact no_through_rim_contact h hc hr (fun h' => hab (hi.trans h'))
      (Physical.mem_owners.mp hb) H
  · exact no_through_rim_contact h hc hr (Ne.symm hi) (Physical.mem_owners.mp ha) H

def SingularState {X : Set Plane} {P : Fin 3 → Set Plane} (T : TwoCuts X P) :=
  {u : Plane × Fin 3 × Set Plane // u.1 ∈ Physical.sites T ∧
    MaximalIn (frontier (P u.2.1)) u.2.2 ∧ Through u.2.2 u.1}

/-- No cardinality upper bound on B is postulated. The actual state, including
its owner and geometrical maximal carrier, injects into the actual interior
multisite *at that same point*. -/
def singularSiteEmbedding {X : Set Plane} {P : Fin 3 → Set Plane}
    (h : Physical.Partition X P) (hc : Convex ℝ X) (T : TwoCuts X P) :
    SingularState T ↪ ↥(Physical.innerSites T) := by
  have interior_site (u : SingularState T) : u.1.1 ∈ Physical.innerSites T := by
    rcases Finset.mem_union.mp u.2.1 with hr | hi
    · exact (no_through_rim_root h hc T hr u.1.2.1 (u.2.2.2.mono u.2.2.1.2.1)).elim
    · exact hi
  let f : SingularState T → ↥(Physical.innerSites T) := fun u => ⟨u.1.1,interior_site u⟩
  refine ⟨f,?_⟩
  rintro ⟨⟨x,i,A⟩,hx,ha,hta⟩ ⟨⟨y,j,B⟩,hy,hb,htb⟩ he
  have hxy : x = y := congrArg Subtype.val he
  subst y
  have hi := interior_site ⟨⟨x,i,A⟩,hx,ha,hta⟩
  have hown := ((Physical.mem_innerSites h T x).mp hi).2
  have hall : Physical.owners P x = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa only [Fintype.card_fin] using hown)
  have all (l : Fin 3) : x ∈ P l := Physical.mem_owners.mp (hall.ge (Finset.mem_univ l))
  have hij : i = j := by
    by_contra hne
    obtain ⟨l,hil,hjl⟩ := (by decide : ∀ i j : Fin 3, i ≠ j →
      ∃ l : Fin 3, i ≠ l ∧ j ≠ l) i j hne
    exact no_two_through_with_third h hne hil hjl (all l) (hta.mono ha.2.1) (htb.mono hb.2.1)
  subst j
  have hab := unique_maximal_of_through (Alpha.jordanPieceTopology _ (h.jordan i)).2.2.2.2 ha hb hta htb.mem
  change A = B at hab
  subst B
  rfl

theorem singular_states_finite {X : Set Plane} {P : Fin 3 → Set Plane}
    (h : Physical.Partition X P) (hc : Convex ℝ X) (T : TwoCuts X P) : Finite (SingularState T) :=
  Finite.of_injective _ (singularSiteEmbedding h hc T).injective

@[simp] theorem singularSiteEmbedding_point {X : Set Plane} {P : Fin 3 → Set Plane}
    (h : Physical.Partition X P) (hc : Convex ℝ X) (T : TwoCuts X P) (u : SingularState T) :
    ((singularSiteEmbedding h hc T u : ↥(Physical.innerSites T)) : Plane) = u.1.1 := rfl

#print axioms singularSiteEmbedding
#print axioms singular_states_finite
end RegularPolygonJordan.Straight
-- END ActualSingular
