import CurvedDudeney.Beta.RoundTwoStraight

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Beta
open Set

theorem placed_jordan (D : Three) (c : Placement) (i : Fin 3) :
    IsJordanPiece (D.placed c i) := by
  cases c with
  | source => exact D.jordan i
  | target =>
    exact Alpha.jordanPiece_image (D.motion i).toHomeomorph (D.jordan i)

theorem placed_closed (D : Three) (c : Placement) (i : Fin 3) :
    IsClosed (D.placed c i) :=
  (Alpha.jordanPieceTopology _ (placed_jordan D c i)).1.isClosed

theorem placed_regular (D : Three) (c : Placement) (i : Fin 3) :
    closure (interior (D.placed c i)) = D.placed c i :=
  (Alpha.jordanPieceTopology _ (placed_jordan D c i)).2.2.2.1

theorem placed_cover (D : Three) (c : Placement) :
    (⋃ i, D.placed c i) = outerRegion c := by
  cases c with
  | source => exact D.sourceCover
  | target => exact D.targetCover

theorem placed_disjoint (D : Three) (c : Placement) {i j : Fin 3} (h : i ≠ j) :
    Disjoint (interior (D.placed c i)) (interior (D.placed c j)) := by
  cases c with
  | source => exact D.sourceDisjoint h
  | target => exact D.targetDisjoint h

theorem placed_frontier_subset (D : Three) (c : Placement) (i : Fin 3) :
    frontier (D.placed c i) ⊆ D.placed c i := by
  rw [frontier, (placed_closed D c i).closure_eq]
  exact sdiff_subset

theorem placed_frontier_image (D : Three) (c : Placement) (i : Fin 3) :
    placementMotion D c i '' frontier (D.pieces i) =
      frontier (D.placed c i) := by
  cases c with
  | source =>
    change (id : Plane → Plane) '' frontier (D.pieces i) = frontier (D.pieces i)
    exact Set.image_id _
  | target => exact (D.motion i).toHomeomorph.image_frontier _

theorem placed_frontier_iff (D : Three) (c : Placement) (i : Fin 3) (x : Plane) :
    placementMotion D c i x ∈ frontier (D.placed c i) ↔ x ∈ frontier (D.pieces i) := by
  rw [← placed_frontier_image]
  exact (placementMotion D c i).injective.mem_set_image

/-- Local two-piece cover lemma. It works for arbitrary regular closed
pieces, using no tangent or boundary measure premise. -/
theorem frontier_shared_on_open {P Q U : Set Plane}
    (hU : IsOpen U) (hP : IsClosed P) (hQ : IsClosed Q)
    (hPr : closure (interior P) = P)
    (hdis : Disjoint (interior P) (interior Q))
    (hcover : U ⊆ P ∪ Q) :
    frontier P ∩ U ⊆ frontier Q ∩ U := by
  intro x hx
  have hxP : x ∈ P := by
    have h := frontier_subset_closure hx.1
    rwa [hP.closure_eq] at h
  have hxQ : x ∈ Q := by
    by_contra hn
    have hv : U ∩ Qᶜ ⊆ P := by
      intro y hy
      exact (hcover hy.1).resolve_right hy.2
    have hi : x ∈ interior P := interior_maximal hv
      (hU.inter hQ.isOpen_compl) ⟨hx.2,hn⟩
    exact hx.1.2 hi
  have hni : x ∉ interior Q := by
    intro hi
    exact Set.disjoint_left.mp (Alpha.interior_disjoint_closed hPr hdis.symm) hi hxP
  exact ⟨⟨subset_closure hxQ,hni⟩,hx.2⟩

/-- An ordinary contact has a genuine open neighbourhood where the two
placed frontiers agree. The third owner is excluded using actual incidence
and closedness, and the exterior is excluded by the exact mark predicate. -/
theorem ordinary_local_frontier {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {c : Placement} {p q : IntrinsicPoint D}
    (h : Ordinary I c p q) :
    ∃ U : Set Plane, IsOpen U ∧ physical c p ∈ U ∧
      frontier (D.placed c p.owner) ∩ U = frontier (D.placed c q.owner) ∩ U := by
  classical
  let x := physical c p
  have hp : x ∈ frontier (D.placed c p.owner) :=
    (mem_actualOwners D c x p.owner).mp (J.actualBoundary c p)
  have hq : x ∈ frontier (D.placed c q.owner) := by
    change physical c p ∈ _
    rw [h.2.1]
    exact (mem_actualOwners D c _ _).mp (J.actualBoundary c q)
  have hpP := placed_frontier_subset D c p.owner hp
  have hxouter : x ∈ outerRegion c := by
    rw [← placed_cover D c]
    exact mem_iUnion.mpr ⟨p.owner,hpP⟩
  have hxint : x ∈ interior (outerRegion c) := by
    by_contra hn
    have howners : ({p.owner,q.owner} : Finset (Fin 3)) ⊆ actualOwners D c x := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact (mem_actualOwners D c _ _).mpr hp
      · exact (mem_actualOwners D c _ _).mpr hq
    have hcard := Finset.card_le_card howners
    have htwo : 2 ≤ (actualOwners D c x).card := by simpa [h.1] using hcard
    have hm : ActualMark D c x := Or.inr (Or.inl ⟨⟨subset_closure hxouter,hn⟩,htwo⟩)
    exact h.2.2.1 ((J.markExact c p).mpr hm)
  have hthird (i : Fin 3) (hip : i ≠ p.owner) (hiq : i ≠ q.owner) :
      x ∉ D.placed c i := by
    intro hi
    have hni : x ∉ interior (D.placed c i) := fun hxi =>
      Set.disjoint_left.mp
        (Alpha.interior_disjoint_closed (placed_regular D c p.owner)
          (placed_disjoint D c hip)) hxi hpP
    have hfr : x ∈ frontier (D.placed c i) := ⟨subset_closure hi,hni⟩
    obtain ⟨r,hr,hphys⟩ := J.allPlacedBoundary c x i ((mem_actualOwners D c x i).mpr hfr)
    have hne : p.owner ≠ r.owner := by rw [hr]; exact hip.symm
    have he : q = r := J.localUnique c p q r h.2.2.1 h.1 hne h.2.1 hphys.symm
    exact hiq (hr.symm.trans (congrArg IntrinsicPoint.owner he.symm))
  let V : Set Plane := ⋂ i : Fin 3, if i = p.owner ∨ i = q.owner then univ else (D.placed c i)ᶜ
  let U := interior (outerRegion c) ∩ V
  have hV : IsOpen V := by
    apply isOpen_iInter_of_finite
    intro i
    split_ifs
    · exact isOpen_univ
    · exact (placed_closed D c i).isOpen_compl
  have hU : IsOpen U := isOpen_interior.inter hV
  have hxU : x ∈ U := by
    refine ⟨hxint,mem_iInter.mpr ?_⟩
    intro i
    by_cases hi : i = p.owner ∨ i = q.owner
    · simp [hi]
    · simp only [if_neg hi,mem_compl_iff]
      exact hthird i (fun he => hi (Or.inl he)) (fun he => hi (Or.inr he))
  have hcov : U ⊆ D.placed c p.owner ∪ D.placed c q.owner := by
    intro y hy
    have hyreg := interior_subset hy.1
    rw [← placed_cover D c] at hyreg
    obtain ⟨i,hi⟩ := mem_iUnion.mp hyreg
    by_cases he : i = p.owner ∨ i = q.owner
    · rcases he with rfl | rfl
      · exact Or.inl hi
      · exact Or.inr hi
    · have hn := mem_iInter.mp hy.2 i
      rw [if_neg he] at hn
      exact (hn hi).elim
  refine ⟨U,hU,hxU,Subset.antisymm ?_ ?_⟩
  · exact frontier_shared_on_open hU (placed_closed D c p.owner)
      (placed_closed D c q.owner) (placed_regular D c p.owner)
      (placed_disjoint D c h.1) hcov
  · exact frontier_shared_on_open hU (placed_closed D c q.owner)
      (placed_closed D c p.owner) (placed_regular D c q.owner)
      (placed_disjoint D c h.1.symm) (by rw [union_comm]; exact hcov)

/-- Intrinsic neighbourhood of the original contact, transported by the
actual placement isometry. -/
theorem ordinary_intrinsic_neighborhood {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {c : Placement} {p q : IntrinsicPoint D}
    (h : Ordinary I c p q) :
    ∃ U : Set Plane, IsOpen U ∧ p.point ∈ U ∧
      ∀ z ∈ frontier (D.pieces p.owner), z ∈ U →
        ordinaryTransport D c p.owner q.owner z ∈ frontier (D.pieces q.owner) := by
  obtain ⟨V,hV,hx,he⟩ := ordinary_local_frontier J h
  let U := placementMotion D c p.owner ⁻¹' V
  refine ⟨U,hV.preimage (placementMotion D c p.owner).isometry.continuous,?_,?_⟩
  · change placementMotion D c p.owner p.point ∈ V
    rw [← physical_eq_motion]
    exact hx
  · intro z hz hzU
    have hmem : placementMotion D c p.owner z ∈ frontier (D.placed c p.owner) ∩ V :=
      ⟨(placed_frontier_iff D c p.owner z).mpr hz,hzU⟩
    rw [he] at hmem
    apply (placed_frontier_iff D c q.owner _).mp
    rw [ordinaryTransport_actual]
    exact hmem.1

/-- Every nondegenerate segment based at an interior point of an open set
has a nondegenerate initial subsegment entirely in that open set. -/
theorem short_segment (U : Set Plane) (hU : IsOpen U) (x y : Plane)
    (hx : x ∈ U) (hxy : x ≠ y) :
    ∃ z : Plane, x ≠ z ∧ segment ℝ x z ⊆ segment ℝ x y ∩ U := by
  let L : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap x y
  have hpre : IsOpen ((L : ℝ → Plane) ⁻¹' U) :=
    hU.preimage AffineMap.lineMap_continuous
  have hzero : (0 : ℝ) ∈ (L : ℝ → Plane) ⁻¹' U := by
    change L 0 ∈ U
    simpa [L] using hx
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hpre 0 hzero
  let t := min (δ/2) (1/2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht1 : t ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hseg : L '' Icc (0 : ℝ) t = segment ℝ x (L t) := by
    rw [← segment_eq_Icc ht.le,image_segment]
    simp [L]
  refine ⟨L t,?_,?_⟩
  · have hi : Function.Injective L := AffineMap.lineMap_injective ℝ hxy
    intro he
    have hz : (0 : ℝ) = t := hi ((by simp [L] : L 0 = x).trans he)
    exact (ne_of_gt ht) hz.symm
  · rw [← hseg]
    rintro z ⟨s,hs,rfl⟩
    refine ⟨lineMap_mem_segment ℝ x y ⟨hs.1,hs.2.trans ht1⟩,?_⟩
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    exact hs.2.trans_lt htδ

theorem isometry_segment (g : Plane ≃ᵢ Plane) (x y : Plane) :
    g '' segment ℝ x y = segment ℝ (g x) (g y) := by
  let a := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  exact image_segment ℝ a x y

/-- Straight one-sided germs are preserved by the actual ordinary seam
map. The proof uses a short segment in the common open neighbourhood. -/
theorem ordinary_straightGerm {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {c : Placement} {p q : IntrinsicPoint D}
    (h : Ordinary I c p q) (hp : StraightGerm p) : StraightGerm q := by
  obtain ⟨y,hy,hseg⟩ := (straightGerm_iff_segment p).mp hp
  obtain ⟨U,hU,hpU,hm⟩ := ordinary_intrinsic_neighborhood J h
  obtain ⟨z,hz,hsmall⟩ := short_segment U hU p.point y hpU hy
  let g := ordinaryTransport D c p.owner q.owner
  have hg : g p.point = q.point := ordinaryTransport_point h
  apply (straightGerm_iff_segment q).mpr
  refine ⟨g z,?_,?_⟩
  · rw [← hg]
    exact g.injective.ne hz
  · rw [← hg,← isometry_segment]
    rintro w ⟨v,hv,rfl⟩
    exact hm v (hseg (hsmall hv).1) (hsmall hv).2

theorem arcPhysical_image {D : Three} (a : IntrinsicArc D) (c : Placement) :
    arcPhysical c a = placementMotion D c a.owner '' a.arc.carrier := by
  cases c with
  | source =>
    change a.arc.carrier = (id : Plane → Plane) '' a.arc.carrier
    exact (Set.image_id _).symm
  | target => rfl

/-- Selection is invariant under an ordinary link: a short segment of
the selected carrier is transported into the other boundary, maximally
extended there, and the two carriers have a genuine positive overlap. -/
theorem ordinary_straightReach {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {c : Placement} {p q : IntrinsicPoint D}
    (h : Ordinary I c p q) (a : IntrinsicArc D) (ha : StraightReach I a)
    (ho : a.owner = p.owner) (hp : p.point ∈ a.arc.carrier) :
    ∃ b : IntrinsicArc D, StraightReach I b ∧ b.owner = q.owner ∧ q.point ∈ b.arc.carrier := by
  have hc : Convex ℝ a.arc.carrier := by rw [ha.1.1]; exact convex_segment (𝕜 := ℝ) a.arc.start a.arc.finish
  obtain ⟨y,hy,hyA⟩ : ∃ y : Plane, p.point ≠ y ∧ y ∈ a.arc.carrier := by
    by_cases he : p.point = a.arc.start
    · exact ⟨a.arc.finish,(by rw [he]; exact Alpha.arc_start_ne_finish a.arc),arcEnd_mem a.arc true⟩
    · exact ⟨a.arc.start,he,arcEnd_mem a.arc false⟩
  have hs : segment ℝ p.point y ⊆ a.arc.carrier := hc.segment_subset hp hyA
  obtain ⟨U,hU,hpU,hm⟩ := ordinary_intrinsic_neighborhood J h
  obtain ⟨z,hz,hsmall⟩ := short_segment U hU p.point y hpU hy
  let g := ordinaryTransport D c p.owner q.owner
  have hg : g p.point = q.point := ordinaryTransport_point h
  have hqz : q.point ≠ g z := by rw [← hg]; exact g.injective.ne hz
  have hqs : segment ℝ q.point (g z) ⊆ frontier (D.pieces q.owner) := by
    rw [← hg,← isometry_segment]
    rintro w ⟨v,hv,rfl⟩
    have hvA := hs (hsmall hv).1
    have hvB := a.boundary hvA
    rw [ho] at hvB
    exact hm v hvB (hsmall hv).2
  let d : IntrinsicArc D := ⟨q.owner,segmentArc q.point (g z) hqz,
    by rw [segmentArc_carrier]; exact hqs⟩
  obtain ⟨b,hb,hbo,hdb⟩ := maximalStraight_extension d (segmentArc_straight q.point (g z) hqz)
  have hbq : b.owner = q.owner := hbo
  have hbp : q.point ∈ b.arc.carrier := by
    apply hdb
    change q.point ∈ (segmentArc q.point (g z) hqz).carrier
    rw [segmentArc_carrier]
    exact left_mem_segment ℝ _ _
  have hbz : g z ∈ b.arc.carrier := by
    apply hdb
    change g z ∈ (segmentArc q.point (g z) hqz).carrier
    rw [segmentArc_carrier]
    exact right_mem_segment ℝ _ _
  have hzA : z ∈ a.arc.carrier := hs (hsmall (right_mem_segment ℝ _ _)).1
  have hOverlap : StraightOverlap a b := by
    refine ⟨ha.1,hb,by rw [ho,hbq]; exact h.1,c,
      placementMotion D c p.owner p.point,placementMotion D c p.owner z,
      (placementMotion D c p.owner).injective.ne hz,?_,?_,?_,?_⟩
    · rw [arcPhysical_image,ho]
      exact ⟨p.point,hp,rfl⟩
    · rw [arcPhysical_image,hbq,← ordinaryTransport_actual D c p.owner q.owner p.point,hg]
      exact ⟨q.point,hbp,rfl⟩
    · rw [arcPhysical_image,ho]
      exact ⟨z,hzA,rfl⟩
    · rw [arcPhysical_image,hbq,← ordinaryTransport_actual D c p.owner q.owner z]
      exact ⟨g z,hbz,rfl⟩
  obtain ⟨_,s,hsm,hmark,hreach⟩ := ha
  exact ⟨b,⟨hb,s,hsm,hmark,hreach.tail hOverlap⟩,hbq,hbp⟩

theorem ordinary_straightReach_iff {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {c : Placement} {p q : IntrinsicPoint D}
    (h : Ordinary I c p q) :
    (∃ a : IntrinsicArc D, StraightReach I a ∧ a.owner = p.owner ∧ p.point ∈ a.arc.carrier) ↔
    (∃ a : IntrinsicArc D, StraightReach I a ∧ a.owner = q.owner ∧ q.point ∈ a.arc.carrier) := by
  constructor
  · rintro ⟨a,ha,ho,hp⟩
    exact ordinary_straightReach J h a ha ho hp
  · rintro ⟨a,ha,ho,hp⟩
    exact ordinary_straightReach J (ordinary_symm h) a ha ho hp

theorem skeleton_of_finite_keys_outer {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (hfin : (straightKeys I).Finite)
    (houter : ∀ c (p : IntrinsicPoint D), physical c p ∈ frontier (outerRegion c) →
      ∃ a : IntrinsicArc D, StraightReach I a ∧ a.owner = p.owner ∧ p.point ∈ a.arc.carrier) :
    ∃ F : Skeleton I, SkeletonCertificate F :=
  skeleton_of_finite_straightKeys J hfin marked_straight_reachable
    (fun _ _ _ h => ordinary_straightGerm J (ordinary_symm h))
    (fun _ _ _ h => ordinary_straightReach_iff J h) houter

/-- A selected occurrence necessarily has a nondegenerate straight germ,
including a point in the middle of a selected interval. -/
theorem selected_hasStraightGerm {D : Three} {I : Incidence D} {F : Skeleton I}
    {p : IntrinsicPoint D} (hp : Selected F p) : StraightGerm p := by
  obtain ⟨a,ha,ho,hp⟩ := hp
  have hs := F.straight a ha
  have hc : Convex ℝ a.arc.carrier := by rw [hs]; exact convex_segment (𝕜 := ℝ) a.arc.start a.arc.finish
  obtain ⟨y,hy,hyA⟩ : ∃ y : Plane, p.point ≠ y ∧ y ∈ a.arc.carrier := by
    by_cases he : p.point = a.arc.start
    · exact ⟨a.arc.finish,(by rw [he]; exact Alpha.arc_start_ne_finish a.arc),arcEnd_mem a.arc true⟩
    · exact ⟨a.arc.start,he,arcEnd_mem a.arc false⟩
  apply (straightGerm_iff_segment p).mpr
  refine ⟨y,hy,?_⟩
  rw [← ho]
  exact (hc.segment_subset hp hyA).trans a.boundary

/-- The current outerCovered field requires more than coverage of outer
edges: it forces a straight germ even at a point-only exterior contact.
This conditional obstruction isolates the additional obligation. -/
theorem outerCovered_requiresStraightGerm {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : SkeletonCertificate F) (c : Placement)
    (p : IntrinsicPoint D) (hp : physical c p ∈ frontier (outerRegion c)) :
    StraightGerm p :=
  selected_hasStraightGerm (S.outerCovered c p hp)


/-- A genuine ordinary seam supplies the locally constant destination owner. -/
theorem ordinary_branch_owner {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {c : Placement} {p q : IntrinsicPoint D}
    (h : Ordinary I c p q) :
    ∃ U : Set Plane, IsOpen U ∧ p.point ∈ U ∧
      ∀ r s : IntrinsicPoint D, Ordinary I c r s →
        r.owner = p.owner → r.point ∈ U → s.owner = q.owner := by
  obtain ⟨U,hU,hpU,hmap⟩ := ordinary_intrinsic_neighborhood J h
  refine ⟨U,hU,hpU,?_⟩
  intro r s hrs howner hrU
  have hr : r.point ∈ frontier (D.pieces p.owner) := by
    rw [← howner]
    exact r.onBoundary
  let z : IntrinsicPoint D :=
    ⟨q.owner,ordinaryTransport D c p.owner q.owner r.point,hmap _ hr hrU⟩
  have hz : r.owner ≠ z.owner := by
    change r.owner ≠ q.owner
    rw [howner]
    exact h.1
  have hphys : physical c r = physical c z := by
    rw [physical_eq_motion,physical_eq_motion]
    change placementMotion D c r.owner r.point =
      placementMotion D c q.owner (ordinaryTransport D c p.owner q.owner r.point)
    rw [howner,ordinaryTransport_actual]
  have he : s = z := J.localUnique c r s z hrs.2.2.1 hrs.1 hz hrs.2.1 hphys
  have ho' := congrArg (fun w : IntrinsicPoint D => w.owner) he
  change s.owner = q.owner at ho'
  exact ho'

theorem phaseCore_forward_ordinary {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (R : SimpleRay F)
    {c : Placement} {p q : IntrinsicPoint D} (h : Ordinary I c p q)
    (hp : p.point ∈ phaseCore R p.owner c) :
    q.point ∈ phaseCore R q.owner c.other := by
  obtain ⟨U,hU,hpU,hbranch⟩ := ordinary_branch_owner J h
  have hb : ∀ n, (R.visit n).atPoint.owner = p.owner →
      (R.visit n).next = c → (R.visit n).atPoint.point ∈ U →
      (R.visit (n+1)).atPoint.owner = q.owner := by
    intro n ho hc hn
    have hs := R.step n
    rw [hc] at hs
    exact hbranch _ _ hs ho hn
  have hm := phaseCore_forward R p.owner q.owner c U hU hb hp hpU
  rw [ordinaryTransport_point h] at hm
  exact hm

theorem phaseCore_backward_ordinary {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (R : SimpleRay F)
    {c : Placement} {p q : IntrinsicPoint D} (h : Ordinary I c.other p q)
    (hp : p.point ∈ phaseCore R p.owner c) :
    q.point ∈ phaseCore R q.owner c.other := by
  obtain ⟨U,hU,hpU,hbranch⟩ := ordinary_branch_owner J h
  have hb : ∀ n, (R.visit (n+1)).atPoint.owner = p.owner →
      (R.visit (n+1)).next = c → (R.visit (n+1)).atPoint.point ∈ U →
      (R.visit n).atPoint.owner = q.owner := by
    intro n ho hc hn
    have hflip := R.flip n
    rw [hc] at hflip
    have hprev : (R.visit n).next = c.other := by
      have he := congrArg Placement.other hflip
      simpa only [other_other] using he.symm
    have hs := ordinary_symm (R.step n)
    rw [hprev] at hs
    exact hbranch _ _ hs ho hn
  have hm := phaseCore_backward R p.owner q.owner c U hU hb hp hpU
  rw [ordinaryTransport_point h] at hm
  exact hm

theorem phaseCore_ordinary_iff {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (R : SimpleRay F)
    {c : Placement} {p q : IntrinsicPoint D} (h : Ordinary I c p q) :
    p.point ∈ phaseCore R p.owner c ↔ q.point ∈ phaseCore R q.owner c.other := by
  constructor
  · exact phaseCore_forward_ordinary J R h
  · intro hq
    have hs : Ordinary I c.other.other q p := by
      rw [other_other]
      exact ordinary_symm h
    have hp := phaseCore_backward_ordinary J R hs hq
    rwa [other_other] at hp


end CurvedDudeney.Beta
