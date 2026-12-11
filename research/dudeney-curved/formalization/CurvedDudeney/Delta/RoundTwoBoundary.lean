import CurvedDudeney.Delta.RoundTwoPartition
import CurvedDudeney.Delta.RoundTwoGeometry
import CurvedDudeney.StraightClosure
import Schoenflies.TwoArcs
import Schoenflies.ArcMonotone

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open Set

/-- Convert an actual upstream simple arc without altering its carrier. -/
theorem arc_from_upstream {A : Set Plane} {p q : Plane}
    (h : Schoenflies.IsArcBetween A p q) :
    ∃ a : Arc, a.carrier = A ∧ a.start = p ∧ a.finish = q := by
  obtain ⟨f,hc,hi,hr,h0,h1⟩ := h
  let a : Arc :=
    { point := fun t => f t.val
      continuous := hc.restrict
      injective := fun x y hxy => Subtype.ext (hi x.property y.property hxy) }
  refine ⟨a,?_,h0,h1⟩
  rw [← hr]
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t.val,t.property,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,rfl⟩

/-- Finite subdivision of an actual Jordan curve at given finite marks.
The two marked anchor points are not additional cutpoints. -/
theorem finite_jordan_partition_endpoints {C : Set Plane} (hC : IsJordanCurve C)
    (marks : Set Plane) (hf : marks.Finite) (p q : Plane)
    (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q) (hpM : p ∈ marks) (hqM : q ∈ marks) :
    ∃ n : ℕ, ∃ arcs : Fin n → Arc,
      (∀ i, (arcs i).carrier ⊆ C) ∧
      (∀ x ∈ C, ∃ i, x ∈ (arcs i).carrier) ∧
      (∀ i j, i ≠ j → Disjoint (Beta.arcOpen (arcs i)) (arcs j).carrier) ∧
      (∀ i, Disjoint (Beta.arcOpen (arcs i)) marks) ∧
      (∀ i b, Beta.arcEnd (arcs i) b ∈ marks) := by
  obtain ⟨A,B,hA,hB,hcov,hmeet⟩ := (Alpha.jordanCurve_iff_upstream.mp hC).two_arcs hp hq hpq
  obtain ⟨a,ha,haStart,haEnd⟩ := arc_from_upstream hA
  obtain ⟨b,hb,hbStart,hbEnd⟩ := arc_from_upstream hB
  let n := Fintype.card {r : ℝ × ℝ // r ∈ cutIntervals (arcCutParameters_finite a marks hf).toFinset}
  let m := Fintype.card {r : ℝ × ℝ // r ∈ cutIntervals (arcCutParameters_finite b marks hf).toFinset}
  obtain ⟨as,hsa,hca,hda,hma,hea⟩ := finite_arc_partition_counted a marks hf
  obtain ⟨bs,hsb,hcb,hdb,hmb,heb⟩ := finite_arc_partition_counted b marks hf
  have endpoint (d : Arc) (h₀ : d.start ∈ marks) (h₁ : d.finish ∈ marks) :
      marks ∪ {d.start,d.finish} ⊆ marks := by
    intro x hx
    rcases hx with hx | hx
    · exact hx
    · rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact h₀
      · rw [Set.mem_singleton_iff.mp hx]
        exact h₁
  have hsuba (i : Fin n) : (as i).carrier ⊆ A := by rw [← ha]; exact hsa i
  have hsubb (j : Fin m) : (bs j).carrier ⊆ B := by rw [← hb]; exact hsb j
  have hcrossa (i : Fin n) (j : Fin m) :
      Disjoint (Beta.arcOpen (as i)) (bs j).carrier := by
    rw [Set.disjoint_left]
    intro x hx hy
    have h : x ∈ A ∩ B := ⟨hsuba i hx.1,hsubb j hy⟩
    rw [hmeet] at h
    have hm : x ∈ marks := by
      rcases Set.mem_insert_iff.mp h with rfl | h'
      · exact hpM
      · rw [Set.mem_singleton_iff] at h'
        rwa [h']
    exact Set.disjoint_left.mp (hma i) hx hm
  have hcrossb (i : Fin m) (j : Fin n) :
      Disjoint (Beta.arcOpen (bs i)) (as j).carrier := by
    rw [Set.disjoint_left]
    intro x hx hy
    have h : x ∈ A ∩ B := ⟨hsuba j hy,hsubb i hx.1⟩
    rw [hmeet] at h
    have hm : x ∈ marks := by
      rcases Set.mem_insert_iff.mp h with rfl | h'
      · exact hpM
      · rw [Set.mem_singleton_iff] at h'
        rwa [h']
    exact Set.disjoint_left.mp (hmb i) hx hm
  let E := Fintype.equivFin (Fin n ⊕ Fin m)
  let family : Fin n ⊕ Fin m → Arc := Sum.elim as bs
  have hc (i : Fin n ⊕ Fin m) : (family i).carrier ⊆ C := by
    cases i with
    | inl i => exact (hsuba i).trans (hcov ▸ subset_union_left)
    | inr i => exact (hsubb i).trans (hcov ▸ subset_union_right)
  have hd (i j : Fin n ⊕ Fin m) (hne : i ≠ j) :
      Disjoint (Beta.arcOpen (family i)) (family j).carrier := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hda i j (fun h => hne (congrArg Sum.inl h))
      | inr j => exact hcrossa i j
    | inr i =>
      cases j with
      | inl j => exact hcrossb i j
      | inr j => exact hdb i j (fun h => hne (congrArg Sum.inr h))
  have hm (i : Fin n ⊕ Fin m) : Disjoint (Beta.arcOpen (family i)) marks := by
    cases i with
    | inl i => exact hma i
    | inr j => exact hmb j
  have he (i : Fin n ⊕ Fin m) (bit : Bool) : Beta.arcEnd (family i) bit ∈ marks := by
    cases i with
    | inl i => exact endpoint a (haStart.symm ▸ hpM) (haEnd.symm ▸ hqM) (hea i bit)
    | inr j => exact endpoint b (hbStart.symm ▸ hpM) (hbEnd.symm ▸ hqM) (heb j bit)
  refine ⟨_,fun i => family (E.symm i),fun i => hc _,?_,?_,fun i => hm _,fun i => he _⟩
  · intro x hx
    rw [← hcov] at hx
    rcases hx with hx | hx
    · rw [← ha] at hx
      obtain ⟨i,hi⟩ := hca x hx
      refine ⟨E (.inl i), ?_⟩
      change x ∈ (family (E.symm (E (.inl i)))).carrier
      rw [Equiv.symm_apply_apply]
      exact hi
    · rw [← hb] at hx
      obtain ⟨j,hj⟩ := hcb x hx
      refine ⟨E (.inr j), ?_⟩
      change x ∈ (family (E.symm (E (.inr j)))).carrier
      rw [Equiv.symm_apply_apply]
      exact hj
  · intro i j hij
    exact hd _ _ (fun h => hij (E.symm.injective h))

theorem finite_jordan_partition {C : Set Plane} (hC : IsJordanCurve C)
    (marks : Set Plane) (hf : marks.Finite) (p q : Plane)
    (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q) (hpM : p ∈ marks) (hqM : q ∈ marks) :
    ∃ n : ℕ, ∃ arcs : Fin n → Arc,
      (∀ i, (arcs i).carrier ⊆ C) ∧
      (∀ x ∈ C, ∃ i, x ∈ (arcs i).carrier) ∧
      (∀ i j, i ≠ j → Disjoint (Beta.arcOpen (arcs i)) (arcs j).carrier) ∧
      (∀ i, Disjoint (Beta.arcOpen (arcs i)) marks) := by
  obtain ⟨n,arcs,hs,hcov,hd,hm,_⟩ := finite_jordan_partition_endpoints hC marks hf p q
    hp hq hpq hpM hqM
  exact ⟨n,arcs,hs,hcov,hd,hm⟩

/-- Actual Jordan-piece boundary, with the cutpoint set from the finite
saturation. At least two distinct boundary cutpoints still have to be
obtained from the two-cut geometry of each owner. -/
theorem finite_intrinsic_boundary {D : Three} {I : Incidence D} (F : Skeleton I)
    (hf : FiniteResidual F) (i : Fin 3) (p q : Plane)
    (hp : p ∈ frontier (D.pieces i)) (hq : q ∈ frontier (D.pieces i))
    (hpq : p ≠ q) (hpM : p ∈ finiteCutpoints F i) (hqM : q ∈ finiteCutpoints F i) :
    ∃ n : ℕ, ∃ arcs : Fin n → IntrinsicArc D,
      (∀ j, (arcs j).owner = i) ∧
      (∀ x ∈ frontier (D.pieces i), ∃ j, x ∈ (arcs j).arc.carrier) ∧
      (∀ j k, j ≠ k → Disjoint (Beta.arcOpen (arcs j).arc) (arcs k).arc.carrier) ∧
      (∀ j, Disjoint (Beta.arcOpen (arcs j).arc) (finiteCutpoints F i)) := by
  have hC := (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2
  obtain ⟨n,arcs,hs,hcov,hd,hm⟩ := finite_jordan_partition hC
    (finiteCutpoints F i) (finiteCutpoints_finite F hf i) p q hp hq hpq hpM hqM
  exact ⟨n,fun j => ⟨i,arcs j,hs j⟩,fun _ => rfl,hcov,hd,hm⟩

/-- Every placement still has exactly the audited regular closed pieces. -/
theorem placed_jordan (D : Three) (c : Placement) (i : Fin 3) :
    IsJordanPiece (D.placed c i) := by
  cases c with
  | source => exact D.jordan i
  | target => exact Alpha.jordanPiece_image (D.motion i).toHomeomorph (D.jordan i)

theorem placed_closed (D : Three) (c : Placement) (i : Fin 3) :
    IsClosed (D.placed c i) :=
  (Alpha.jordanPieceTopology _ (placed_jordan D c i)).1.isClosed

theorem placed_cover (D : Three) (c : Placement) :
    (⋃ i, D.placed c i) = outerRegion c := by
  cases c with
  | source => exact D.sourceCover
  | target => exact D.targetCover

theorem placed_disjoint (D : Three) (c : Placement) :
    Pairwise (fun i j => Disjoint (interior (D.placed c i)) (interior (D.placed c j))) := by
  cases c with
  | source => exact D.sourceDisjoint
  | target => exact D.targetDisjoint

/-- An intrinsic boundary point in the interior of the outer region has
another actual boundary owner. This follows from closedness and the
exact finite cover, not a presumed incidence graph. -/
theorem other_owner_of_interior_boundary (D : Three) (c : Placement)
    (i : Fin 3) (x : Plane) (hx : x ∈ interior (outerRegion c))
    (hxi : x ∈ frontier (D.placed c i)) :
    ∃ j : Fin 3, j ≠ i ∧ x ∈ frontier (D.placed c j) := by
  classical
  have hmem : x ∈ D.placed c i := by
    have hc := hxi.1
    rwa [(placed_closed D c i).closure_eq] at hc
  by_contra! hn
  have hother (j : Fin 3) (hj : j ≠ i) : x ∉ D.placed c j := by
    intro hxj
    have hreg := (Alpha.jordanPieceTopology _ (placed_jordan D c i)).2.2.2.1
    have hd := Alpha.interior_disjoint_closed hreg (placed_disjoint D c hj)
    have hnint : x ∉ interior (D.placed c j) := fun h => Set.disjoint_left.mp hd h hmem
    exact hn j hj ⟨subset_closure hxj,hnint⟩
  let U := interior (outerRegion c) ∩
    ⋂ j : Fin 3, if j = i then univ else (D.placed c j)ᶜ
  have hU : IsOpen U := by
    apply isOpen_interior.inter
    apply isOpen_iInter_of_finite
    intro j
    split
    · exact isOpen_univ
    · exact (placed_closed D c j).isOpen_compl
  have hxU : x ∈ U := by
    refine ⟨hx,mem_iInter.mpr ?_⟩
    intro j
    by_cases hj : j = i
    · rw [if_pos hj]
      exact mem_univ _
    · rw [if_neg hj]
      exact hother j hj
  have hsub : U ⊆ D.placed c i := by
    intro y hy
    have hyout : y ∈ outerRegion c := interior_subset hy.1
    rw [← placed_cover D c] at hyout
    obtain ⟨j,hyj⟩ := mem_iUnion.mp hyout
    by_cases hj : j = i
    · simpa only [hj] using hyj
    · have hno := mem_iInter.mp hy.2 j
      rw [if_neg hj] at hno
      exact (hno hyj).elim
  exact hxi.2 (hU.subset_interior_iff.mpr hsub hxU)

/-- At every point of a residual open gap there is exactly one actual
ordinary matching point in the same placement, and it also lies off the
selected carriers and residual cutpoints. -/
theorem ordinary_match_off_saturation {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : Beta.SkeletonCertificate F)
    (outer : UnmarkedExteriorStraight I)
    (p : IntrinsicPoint D) (c : Placement)
    (hs : ¬ Beta.Selected F p) (hr : p ∉ F.residual) :
    ∃! q : IntrinsicPoint D, Ordinary I c p q ∧ ¬ Beta.Selected F q ∧ q ∉ F.residual := by
  have hboundary := (mem_actualOwners D c (physical c p) p.owner).mp (J.actualBoundary c p)
  have hxmem : physical c p ∈ D.placed c p.owner := by
    have hc := hboundary.1
    rwa [(placed_closed D c p.owner).closure_eq] at hc
  have hxout : physical c p ∈ outerRegion c := by
    rw [← placed_cover D c]
    exact mem_iUnion.mpr ⟨p.owner,hxmem⟩
  have hmark := off_saturation_not_actualMark J S p c hs hr
  have hpmark : p.point ∉ I.marks c p.owner := fun h => hmark ((J.markExact c p).1 h)
  have hxint : physical c p ∈ interior (outerRegion c) := by
    by_contra hn
    have hfr : physical c p ∈ frontier (outerRegion c) := ⟨subset_closure hxout,hn⟩
    exact hs (S.outerCovered c p (outer c p hpmark hfr))
  obtain ⟨j,hj,hxj⟩ := other_owner_of_interior_boundary D c p.owner _ hxint hboundary
  obtain ⟨q,hqo,hqpt⟩ := J.allPlacedBoundary c (physical c p) j
    ((mem_actualOwners D c _ j).2 hxj)
  have hpq : p.owner ≠ q.owner := by rw [hqo]; exact hj.symm
  have hqmark : q.point ∉ I.marks c q.owner := by
    intro h
    apply hmark
    rw [← hqpt]
    exact (J.markExact c q).1 h
  have ho : Ordinary I c p q := ⟨hpq,hqpt.symm,hpmark,hqmark⟩
  have hqs : ¬ Beta.Selected F q := fun h => hs ((S.ordinaryClosed c p q ho).2 h)
  have hqr : q ∉ F.residual := by
    intro h
    exact hr (residual_contact_closed S h ⟨hqs,hs,hpq.symm,⟨c,hqpt⟩⟩)
  refine ⟨q,⟨ho,hqs,hqr⟩,?_⟩
  intro r h
  exact J.localUnique c p r q hpmark h.1.1 hpq h.1.2.1 ho.2.1

end CurvedDudeney.Delta
