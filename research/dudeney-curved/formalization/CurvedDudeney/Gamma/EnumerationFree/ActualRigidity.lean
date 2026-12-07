import CurvedDudeney.Gamma.EnumerationFree.SevenRigidity
import CurvedDudeney.Eta.EnumerationFree.Terminal

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Gamma
open EnumerationFree Set
open scoped BigOperators Classical

section ActualSites

variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E}

/-- In the synchronized diagram the physical sites are not virtual tags. -/
theorem synchronized_sitePoint_injective (S : SynchronizedIncidence W) (c : Placement) :
    Function.Injective (S.diagram.sitePoint c) := by
  intro s t h
  obtain ⟨e,b,he⟩ := S.allSites c s
  obtain ⟨f,d,hf⟩ := S.allSites c t
  rw [← he,← hf]
  apply (S.siteEq c e f b d).mpr
  rw [← S.diagram.siteCoordinates,← S.diagram.siteCoordinates,he,hf]
  exact h

/-- The degree of the full corner multigraph is exactly the actual
owner count. Distinct corners with the same opposite site are retained. -/
theorem synchronized_degree_eq_owners (S : SynchronizedIncidence W)
    (c : Placement) (s : Fin (S.diagram.siteCount c)) :
    arcDegree S.diagram c s = (actualOwners D c (S.diagram.sitePoint c s)).card := by
  classical
  let A := Finset.univ.filter (fun e : Fin S.diagram.edgeCount => S.diagram.site c e true = s)
  have hmem (e : Fin S.diagram.edgeCount) :
      e ∈ A ↔ S.diagram.site c e true = s := by simp [A]
  have howner (e : Fin S.diagram.edgeCount) (he : e ∈ A) :
      S.diagram.owner e ∈ actualOwners D c (S.diagram.sitePoint c s) := by
    -- The unique corner at this site for the given owner is also an actual owner:
    -- membership follows directly from the endpoint provenance below.
    have hs := (hmem e).mp he
    have hv := S.diagram.siteCoordinates c e true
    rw [hs] at hv
    apply (mem_actualOwners D c _ _).mpr
    rw [hv]
    cases c
    · rw [(S.diagram.coordinates e true).1,S.endpoints,S.ownerExact]
      exact (S.arc e).boundary (Beta.arcEnd_mem _ _)
    · rw [(S.diagram.coordinates e true).2,S.endpoints,S.ownerExact]
      change (D.motion (S.arc e).owner).toHomeomorph _ ∈
        frontier ((D.motion (S.arc e).owner).toHomeomorph '' D.pieces (S.arc e).owner)
      rw [← (D.motion (S.arc e).owner).toHomeomorph.image_frontier]
      exact ⟨_,(S.arc e).boundary (Beta.arcEnd_mem _ _),rfl⟩
  have hi : Set.InjOn S.diagram.owner (↑A : Set (Fin S.diagram.edgeCount)) := by
    intro e he f hf h
    have ho := howner e he
    obtain ⟨g,hg,hu⟩ := (S.allOwners c s (S.diagram.owner e)).mp ho
    exact (hu e ⟨rfl,(hmem e).mp he⟩).trans (hu f ⟨h.symm,(hmem f).mp hf⟩).symm
  have hset : A.image S.diagram.owner = actualOwners D c (S.diagram.sitePoint c s) := by
    ext i
    constructor
    · intro hi
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
      exact howner e he
    · intro hi
      obtain ⟨e,he,_⟩ := (S.allOwners c s i).mp hi
      exact Finset.mem_image.mpr ⟨e,(hmem e).mpr he.2,he.1⟩
  unfold arcDegree
  calc
    _ = A.card := by
      apply congrArg Finset.card
      ext i
      simp [A]
    _ = (A.image S.diagram.owner).card := (Finset.card_image_of_injOn hi).symm
    _ = _ := congrArg Finset.card hset

/-- Any trivalent actual corner site is an interior or exterior triple. -/
theorem synchronized_branch_triple (S : SynchronizedIncidence W)
    (c : Placement) (s : Fin (S.diagram.siteCount c))
    (hd : arcDegree S.diagram c s = 3) : TripleSite D c (S.diagram.sitePoint c s) := by
  classical
  let x := S.diagram.sitePoint c s
  have hc : (actualOwners D c x).card = 3 :=
    (synchronized_degree_eq_owners S c s).symm.trans hd
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (actualOwners D c x).card by omega)
  have hm := Alpha.frontierPlacedSubset D c i ((mem_actualOwners D c x i).mp hi)
  have hx : x ∈ outerRegion c := Alpha.placedSubset D c i hm
  by_cases h : x ∈ interior (outerRegion c)
  · exact Or.inl ⟨h,hc⟩
  · exact Or.inr ⟨⟨⟨subset_closure hx,h⟩,by omega⟩,hc⟩

/-- Each degree-three site injects into the genuine physical triple set. -/
theorem synchronized_branch_count_le (J : IncidenceGeometry I) (S : SynchronizedIncidence W)
    (c : Placement) :
    (Finset.univ.filter (fun s : Fin (S.diagram.siteCount c) => arcDegree S.diagram c s = 3)).card
      ≤ (Eta.tripleSitesAt J c).card := by
  classical
  let A := Finset.univ.filter (fun s : Fin (S.diagram.siteCount c) => arcDegree S.diagram c s = 3)
  have hi : Set.InjOn (S.diagram.sitePoint c) (↑A : Set (Fin (S.diagram.siteCount c))) :=
    (synchronized_sitePoint_injective S c).injOn
  have hsub : A.image (S.diagram.sitePoint c) ⊆ Eta.tripleSitesAt J c := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    have hd : arcDegree S.diagram c s = 3 := by simpa [A] using hs
    exact (Eta.mem_tripleSitesAt J c _).mpr (synchronized_branch_triple S c s hd)
  calc
    _ = A.card := by
      apply congrArg Finset.card
      ext i
      simp [A]
    _ = (A.image (S.diagram.sitePoint c)).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Counting branch sites by their actual connected component. -/
theorem corner_branch_total (C : CornerComponents E) (c : Placement) :
    (∑ q, C.branches q c) =
      (Finset.univ.filter (fun s : Fin (S.diagram.siteCount c) => arcDegree S.diagram c s = 3)).card := by
  classical
  have h := sum_fiber_card (fun s : Fin (S.diagram.siteCount c) => C.component ⟨c,s⟩)
    (fun s => arcDegree S.diagram c s = 3)
  refine Eq.trans ?_ (h.trans ?_)
  · apply Finset.sum_congr rfl
    intro q _
    unfold CornerComponents.branches
    apply congrArg Finset.card
    ext s
    simp only [Finset.mem_filter]
  · congr 1
    ext s
    simp only [Finset.mem_filter]

/-- Physical exterior junctions counted in the cyclic list inject into
the actual incidence junction set. This does not assume exact counts. -/
theorem exterior_junction_count_le (J : IncidenceGeometry I) (E : ExteriorData S)
    (c : Placement) :
    (Finset.univ.filter (fun i : Fin (2*E.m) => (E.leaf i).val.1 = c ∧ E.junction i)).card
      ≤ (J.junctions c).card := by
  classical
  let A := Finset.univ.filter (fun i : Fin (2*E.m) => (E.leaf i).val.1 = c ∧ E.junction i)
  have hm (i : Fin (2*E.m)) :
      i ∈ A ↔ (E.leaf i).val.1 = c ∧ E.junction i := by simp [A]
  have hi : Set.InjOn E.vertex (↑A : Set (Fin (2*E.m))) := by
    intro i hi j hj he
    exact E.vertexInjective i j (((hm i).mp hi).1.trans ((hm j).mp hj).1.symm) he
  have hsub : A.image E.vertex ⊆ J.junctions c := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hc,hj⟩ := (hm i).mp hi
    unfold ExteriorData.junction at hj
    rw [hc] at hj
    exact (J.junctionExact c _).mpr hj
  calc
    _ = A.card := by
      apply congrArg Finset.card
      ext i
      simp [A]
    _ = (A.image E.vertex).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- The degree-three budget needed in the seven-pair proof follows
from the actual port/triple identity in the independent η development. -/
theorem actual_corner_branch_budget (J : IncidenceGeometry I) (C : CornerComponents E) :
    (∑ q, (C.branches q .source + C.branches q .target)) ≤ 8-(E.jT+E.jS) := by
  classical
  have ht : E.jT ≤ (J.junctions .source).card := by
    refine le_trans ?_ (exterior_junction_count_le J E .source)
    unfold ExteriorData.jT ExteriorData.onSource
    apply Finset.card_le_card
    intro i hi
    simpa only [Finset.mem_filter] using hi
  have hs : E.jS ≤ (J.junctions .target).card := by
    refine le_trans ?_ (exterior_junction_count_le J E .target)
    unfold ExteriorData.jS ExteriorData.onSource
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    cases hc : (E.leaf i).val.1 <;> simp_all
  rw [Finset.sum_add_distrib,corner_branch_total C .source,corner_branch_total C .target]
  have hbT := synchronized_branch_count_le J S .source
  have hbS := synchronized_branch_count_le J S .target
  have hpT := Eta.junction_triple_budget J .source
  have hpS := Eta.junction_triple_budget J .target
  omega

end ActualSites

section ActualExterior

variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}

/-- Both endpoint flags of every synchronized arc are on its actual
physical arc, before any exterior order is considered. -/
theorem synchronized_endpoint_mem (S : SynchronizedIncidence W)
    (c : Placement) (e : Fin S.diagram.edgeCount) (b : Bool) :
    S.diagram.placedVertex c e b ∈ Beta.arcPhysical c (S.arc e) := by
  cases c
  · rw [(S.diagram.coordinates e b).1,S.endpoints]
    exact Beta.arcEnd_mem _ _
  · rw [(S.diagram.coordinates e b).2,S.ownerExact,S.endpoints]
    exact ⟨_,Beta.arcEnd_mem _ _,rfl⟩

/-- Actual start and end of the exterior interval, with both flags retained. -/
theorem exterior_endpoints_mem (E : ExteriorData S) (i : Fin (2*E.m)) :
    E.vertex i ∈ Beta.arcPhysical (E.leaf i).val.1 (S.arc (E.leaf i).val.2) ∧
    E.vertex (E.next i) ∈ Beta.arcPhysical (E.leaf i).val.1 (S.arc (E.leaf i).val.2) := by
  constructor
  · rw [E.vertexStart]
    exact synchronized_endpoint_mem S _ _ _
  · rw [E.vertexEnd]
    exact synchronized_endpoint_mem S _ _ _

theorem exterior_endpoints_on_row (E : ExteriorData S) (i : Fin (2*E.m)) :
    OnExteriorRow (E.leaf i).val.1 (E.side i).val (E.vertex i) ∧
    OnExteriorRow (E.leaf i).val.1 (E.side i).val (E.vertex (E.next i)) :=
  ⟨E.actualSide i (exterior_endpoints_mem E i).1,
    E.actualSide i (exterior_endpoints_mem E i).2⟩

/-- A side of degree one has an actual unique interval whose length
is the demand of that side, by the exact side-order and side-sum laws. -/
theorem exterior_single_side (E : ExteriorData S) (r : Fin 7)
    (h : E.sideDegree r = 1) :
    ∃ i, E.side i = r ∧ (∀ j, E.side j = r → j = i) ∧ E.length i = sideDemand r := by
  classical
  unfold ExteriorData.sideDegree at h
  cases he : E.sideOrder r with
  | nil => simp [he] at h
  | cons i l =>
    have hl : l = [] := by
      have hz : l.length = 0 := by simpa [he] using h
      exact List.length_eq_zero_iff.mp hz
    have hi := (E.sideExact r i).mp (by simp [he])
    have hu (j : Fin (2*E.m)) (hj : E.side j = r) : j = i := by
      have hm := (E.sideExact r j).mpr hj
      simpa [he,hl] using hm
    refine ⟨i,hi,hu,?_⟩
    have hs := E.sideSum r
    rw [Finset.sum_eq_single i] at hs
    · simpa [hi] using hs
    · intro j _ hj
      have hn : E.side j ≠ r := fun hr => hj (hu j hr)
      simp [hn]
    · simp

/-- Horizontal full-length segment endpoints contain both corners
on the same horizontal edge. -/
private theorem horizontal_full_corner {x y p : Plane}
    (hx : x ∈ square equalAreaSide) (hy : y ∈ square equalAreaSide)
    (hx1 : x 1 = p 1) (hy1 : y 1 = p 1)
    (hd : dist x y = equalAreaSide)
    (hp : p 0 = 0 ∨ p 0 = equalAreaSide) : p = x ∨ p = y := by
  change 0 ≤ x 0 ∧ x 0 ≤ equalAreaSide ∧ _ at hx
  change 0 ≤ y 0 ∧ y 0 ≤ equalAreaSide ∧ _ at hy
  have hsq : (x 0-y 0)^2 = equalAreaSide^2 := by
    have h := Eta.plane_dist_sq x y
    rw [hd,hx1,hy1] at h
    nlinarith only [h]
  rcases Eta.interval_diameter_eq hx.1 hx.2.1 hy.1 hy.2.1 hsq with h|h
  · rcases hp with hp|hp
    · left
      ext k
      fin_cases k
      · exact hp.trans h.1.symm
      · exact hx1.symm
    · right
      ext k
      fin_cases k
      · exact hp.trans h.2.symm
      · exact hy1.symm
  · rcases hp with hp|hp
    · right
      ext k
      fin_cases k
      · exact hp.trans h.2.symm
      · exact hy1.symm
    · left
      ext k
      fin_cases k
      · exact hp.trans h.1.symm
      · exact hx1.symm

/-- Vertical version of the endpoint lemma. -/
private theorem vertical_full_corner {x y p : Plane}
    (hx : x ∈ square equalAreaSide) (hy : y ∈ square equalAreaSide)
    (hx0 : x 0 = p 0) (hy0 : y 0 = p 0)
    (hd : dist x y = equalAreaSide)
    (hp : p 1 = 0 ∨ p 1 = equalAreaSide) : p = x ∨ p = y := by
  change 0 ≤ x 0 ∧ x 0 ≤ equalAreaSide ∧ 0 ≤ x 1 ∧ x 1 ≤ equalAreaSide at hx
  change 0 ≤ y 0 ∧ y 0 ≤ equalAreaSide ∧ 0 ≤ y 1 ∧ y 1 ≤ equalAreaSide at hy
  have hsq : (x 1-y 1)^2 = equalAreaSide^2 := by
    have h := Eta.plane_dist_sq x y
    rw [hd,hx0,hy0] at h
    nlinarith only [h]
  rcases Eta.interval_diameter_eq hx.2.2.1 hx.2.2.2 hy.2.2.1 hy.2.2.2 hsq with h|h
  · rcases hp with hp|hp
    · left
      ext k
      fin_cases k
      · exact hx0.symm
      · exact hp.trans h.1.symm
    · right
      ext k
      fin_cases k
      · exact hy0.symm
      · exact hp.trans h.2.symm
  · rcases hp with hp|hp
    · right
      ext k
      fin_cases k
      · exact hy0.symm
      · exact hp.trans h.2.symm
    · left
      ext k
      fin_cases k
      · exact hx0.symm
      · exact hp.trans h.1.symm

/-- The two physical endpoints of a full square side are precisely
its two polygon corners, regardless of the induced orientation. -/
theorem square_row_full_corner (D : Three) (r : Fin 7) (hr : 3 ≤ r.val)
    (x y p : Plane)
    (hx : OnExteriorRow .target r.val x) (hy : OnExteriorRow .target r.val y)
    (hp : OnExteriorRow .target r.val p) (hc : OuterCorner .target p)
    (hd : dist x y = equalAreaSide) : p = x ∨ p = y := by
  have hX : x ∈ square equalAreaSide :=
    (Alpha.outerClosed D .target).closure_eq.le (frontier_subset_closure hx.1)
  have hY : y ∈ square equalAreaSide :=
    (Alpha.outerClosed D .target).closure_eq.le (frontier_subset_closure hy.1)
  have hrow : r.val=3 ∨ r.val=4 ∨ r.val=5 ∨ r.val=6 := by omega
  have hx' := hx.2
  have hy' := hy.2
  have hp' := hp.2
  rcases hrow with h|h|h|h
  · simp [h] at hx' hy' hp'
    exact horizontal_full_corner hX hY (hx'.trans hp'.symm) (hy'.trans hp'.symm) hd hc.1
  · simp [h] at hx' hy' hp'
    exact vertical_full_corner hX hY (hx'.trans hp'.symm) (hy'.trans hp'.symm) hd hc.2
  · simp [h] at hx' hy' hp'
    exact horizontal_full_corner hX hY (hx'.trans hp'.symm) (hy'.trans hp'.symm) hd hc.1
  · simp [h] at hx' hy' hp'
    exact vertical_full_corner hX hY (hx'.trans hp'.symm) (hy'.trans hp'.symm) hd hc.2

theorem target_arcPhysical_subset_placed (a : IntrinsicArc D) :
    Beta.arcPhysical .target a ⊆ D.placed .target a.owner := by
  rintro z ⟨x,hx,rfl⟩
  exact ⟨x,Alpha.frontierPlacedSubset D .source a.owner (a.boundary hx),rfl⟩

/-- A full side supplies both actual corner points in a single
piece and identifies each as one of the two exterior flags. -/
theorem full_square_side_corners (E : ExteriorData S)
    (r : Fin 7) (hr : 3 ≤ r.val) (h : E.sideDegree r = 1) :
    ∃ i, E.side i = r ∧ (E.leaf i).val.1 = .target ∧
      ∀ p : Plane, OnExteriorRow .target r.val p → OuterCorner .target p →
        (p = E.vertex i ∨ p = E.vertex (E.next i)) ∧
        p ∈ D.placed .target (S.arc (E.leaf i).val.2).owner := by
  obtain ⟨i,hi,_,hl⟩ := exterior_single_side E r h
  have hc : (E.leaf i).val.1 = .target := by
    rw [E.placementExact,hi,sidePlacement,if_neg (by omega)]
  have hd : dist (E.vertex i) (E.vertex (E.next i)) = equalAreaSide := by
    rw [← E.lengthExact,hl,sideDemand,if_neg (by omega)]
  have hrows := exterior_endpoints_on_row E i
  rw [hi,hc] at hrows
  refine ⟨i,hi,hc,?_⟩
  intro p hp ht
  have he := square_row_full_corner D r hr _ _ p hrows.1 hrows.2 hp ht hd
  have hm := exterior_endpoints_mem E i
  rw [hc] at hm
  refine ⟨he, target_arcPhysical_subset_placed _ ?_⟩
  rcases he with he|he
  · exact he.symm ▸ hm.1
  · exact he.symm ▸ hm.2

/-- Vanishing split count means that every actual exterior square
tip, including an interval's terminal flag, is not a junction. -/
theorem unsplit_square_tip_not_junction (E : ExteriorData S) (h : E.splitS = 0)
    (i : Fin (2*E.m)) (hc : (E.leaf i).val.1 = .target)
    (ht : OuterCorner .target (E.vertex i)) :
    ¬ ExteriorJunction D .target (E.vertex i) := by
  classical
  intro hj
  unfold ExteriorData.splitS at h
  have hz := Finset.card_eq_zero.mp h
  apply (Finset.eq_empty_iff_forall_notMem.mp hz) i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨by simp [ExteriorData.onSource,hc],
    by simpa [ExteriorData.tip,hc] using ht,
    by simpa [ExteriorData.junction,hc] using hj⟩

/-- The same physical tip cannot belong to two owners when unsplit. -/
theorem unsplit_square_tip_owner_unique (E : ExteriorData S) (h : E.splitS = 0)
    (i : Fin (2*E.m)) (hc : (E.leaf i).val.1 = .target)
    (ht : OuterCorner .target (E.vertex i)) (hf : E.vertex i ∈ frontier (outerRegion .target))
    (a b : Fin 3) (ha : E.vertex i ∈ D.placed .target a)
    (hb : E.vertex i ∈ D.placed .target b) : a=b := by
  classical
  by_contra hn
  have h1 := (Alpha.actualOwners_at_outer hf a).mpr ha
  have h2 := (Alpha.actualOwners_at_outer hf b).mpr hb
  have hsub : ({a,b} : Finset (Fin 3)) ⊆ actualOwners D .target (E.vertex i) := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact h1
    · exact h2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hn] at hcard
  exact unsplit_square_tip_not_junction E h i hc ht ⟨hf,hcard⟩

private theorem square_corner_point (u v : ℝ)
    (hu : u=0 ∨ u=equalAreaSide) (hv : v=0 ∨ v=equalAreaSide) :
    OuterCorner .target (point u v) ∧ point u v ∈ frontier (outerRegion .target) := by
  have hs : 0 < equalAreaSide := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))
  have hmem : point u v ∈ square equalAreaSide := by
    change 0 ≤ point u v 0 ∧ point u v 0 ≤ equalAreaSide ∧
      0 ≤ point u v 1 ∧ point u v 1 ≤ equalAreaSide
    rw [point_zero,point_one]
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> exact
      ⟨by linarith,by linarith,by linarith,by linarith⟩
  exact ⟨by simpa [OuterCorner] using And.intro hu hv,
    Eta.square_edge_frontier hmem (by
      rw [point_zero,point_one]
      rcases hu with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h))⟩

/-- Adjacent target rows have a common corner and two other corners
at diagonal distance. Only the fixed physical square coordinates
are used, not possible dissection profiles. -/
theorem adjacent_square_rows (a b : Fin 7) (ha : 3 ≤ a.val) (hb : b.val=a.val+1) :
    ∃ p q z : Plane, OuterCorner .target p ∧ OuterCorner .target q ∧
      OuterCorner .target z ∧
      OnExteriorRow .target a.val p ∧ OnExteriorRow .target a.val z ∧
      OnExteriorRow .target b.val q ∧ OnExteriorRow .target b.val z ∧
      dist p q ^ 2 = 2 * equalAreaSide^2 := by
  let s := equalAreaSide
  have h00 := square_corner_point 0 0 (Or.inl rfl) (Or.inl rfl)
  have h10 := square_corner_point s 0 (Or.inr rfl) (Or.inl rfl)
  have h11 := square_corner_point s s (Or.inr rfl) (Or.inr rfl)
  have h01 := square_corner_point 0 s (Or.inl rfl) (Or.inr rfl)
  have hcases : a.val=3 ∨ a.val=4 ∨ a.val=5 := by omega
  rcases hcases with h|h|h
  · have hb4 : b.val=4 := by omega
    refine ⟨point 0 0,point s s,point s 0,h00.1,h11.1,h10.1,
      ⟨h00.2,?_⟩,⟨h10.2,?_⟩,⟨h11.2,?_⟩,⟨h10.2,?_⟩,?_⟩
    · simp [h]
    · simp [h]
    · simp [hb4,s,point_zero,point_one]
    · simp [hb4,s,point_zero,point_one]
    · rw [Eta.plane_dist_sq,point_zero,point_zero,point_one,point_one]
      change (0-s)^2+(0-s)^2=2*s^2
      ring
  · have hb5 : b.val=5 := by omega
    refine ⟨point s 0,point 0 s,point s s,h10.1,h01.1,h11.1,
      ⟨h10.2,?_⟩,⟨h11.2,?_⟩,⟨h01.2,?_⟩,⟨h11.2,?_⟩,?_⟩
    · simp [h,s,point_zero,point_one]
    · simp [h,s,point_zero,point_one]
    · simp [hb5,s,point_zero,point_one]
    · simp [hb5,s,point_zero,point_one]
    · rw [Eta.plane_dist_sq,point_zero,point_zero,point_one,point_one]
      change (s-0)^2+(0-s)^2=2*s^2
      ring
  · have hb6 : b.val=6 := by omega
    refine ⟨point s s,point 0 0,point 0 s,h11.1,h00.1,h01.1,
      ⟨h11.2,?_⟩,⟨h01.2,?_⟩,⟨h00.2,?_⟩,⟨h01.2,?_⟩,?_⟩
    · simp [h,s,point_zero,point_one]
    · simp [h,s,point_zero,point_one]
    · simp [hb6]
    · simp [hb6]
    · rw [Eta.plane_dist_sq,point_zero,point_zero,point_one,point_one]
      change (s-0)^2+(s-0)^2=2*s^2
      ring

/-- Two consecutive full square sides would put opposite square tips
in one actual piece, using only the unsplit common tip. -/
theorem unsplit_no_consecutive_full_square (E : ExteriorData S) (hs : E.splitS=0)
    (a b : Fin 7) (ha : 3 ≤ a.val) (hb : b.val=a.val+1)
    (hda : E.sideDegree a=1) (hdb : E.sideDegree b=1) : False := by
  obtain ⟨p,q,z,hp,hq,hz,hpa,hza,hqb,hzb,hd⟩ := adjacent_square_rows a b ha hb
  obtain ⟨i,_,hi,HA⟩ := full_square_side_corners E a ha hda
  obtain ⟨j,_,hj,HB⟩ := full_square_side_corners E b (by omega) hdb
  have hpi := (HA p hpa hp).2
  have hqj := (HB q hqb hq).2
  obtain ⟨hzi,hziP⟩ := HA z hza hz
  have hzjP := (HB z hzb hz).2
  have he : (S.arc (E.leaf i).val.2).owner = (S.arc (E.leaf j).val.2).owner := by
    rcases hzi with h|h
    · exact unsplit_square_tip_owner_unique E hs i hi (h ▸ hz) (h ▸ hza.1)
        _ _ (h ▸ hziP) (h ▸ hzjP)
    · have hc : (E.leaf (E.next i)).val.1 = .target := (E.nextPlacement i).trans hi
      exact unsplit_square_tip_owner_unique E hs (E.next i) hc (h ▸ hz) (h ▸ hza.1)
        _ _ (h ▸ hziP) (h ▸ hzjP)
  rw [← he] at hqj
  exact Eta.noOppositeSquareCorners D _ p q hpi hqj hd

end ActualExterior

/-- The exact v6 provider. The input is the actual finite instance
from the shared contract, not any additional geometric assumptions. -/
theorem certifiedSevenRigidity : CertifiedSevenRigidity := by
  intro A hm
  exact seven_rigidity_of_branch_bound A.budget A.balance A.classes hm
    (actual_corner_branch_budget A.J A.corners)
    (fun hs => unsplit_no_consecutive_full_square A.exterior hs)

end CurvedDudeney.Gamma
