import CurvedDudeney.Alpha
import CurvedDudeney.IncidenceGeometry

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set unitInterval

theorem placedJordan (D : Three) (c : Placement) (i : Fin 3) :
    IsJordanPiece (D.placed c i) := by
  cases c
  · exact D.jordan i
  · exact jordanPiece_image (D.motion i).toHomeomorph (D.jordan i)

theorem placedCover (D : Three) (c : Placement) :
    (⋃ i, D.placed c i) = outerRegion c := by
  cases c
  · exact D.sourceCover
  · exact D.targetCover

theorem placedDisjoint (D : Three) (c : Placement) :
    Pairwise fun i j => Disjoint (interior (D.placed c i))
      (interior (D.placed c j)) := by
  cases c
  · exact D.sourceDisjoint
  · exact D.targetDisjoint

theorem placedClosed (D : Three) (c : Placement) (i : Fin 3) :
    IsClosed (D.placed c i) :=
  (jordanPieceTopology _ (placedJordan D c i)).1.isClosed

theorem outerClosed (D : Three) (c : Placement) : IsClosed (outerRegion c) := by
  rw [← placedCover D c]
  exact isClosed_iUnion_of_finite (placedClosed D c)

theorem placedSubset (D : Three) (c : Placement) (i : Fin 3) :
    D.placed c i ⊆ outerRegion c :=
  fun _ hx => (placedCover D c).le (mem_iUnion.mpr ⟨i,hx⟩)

theorem frontierPlacedSubset (D : Three) (c : Placement) (i : Fin 3) :
    frontier (D.placed c i) ⊆ D.placed c i :=
  frontier_subset_closure.trans (placedClosed D c i).closure_eq.le

theorem actualBoundary {D : Three} (c : Placement) (p : IntrinsicPoint D) :
    p.owner ∈ actualOwners D c (physical c p) := by
  rw [mem_actualOwners]
  cases c
  · exact p.onBoundary
  · change (D.motion p.owner).toHomeomorph p.point ∈
      frontier ((D.motion p.owner).toHomeomorph '' D.pieces p.owner)
    rw [← (D.motion p.owner).toHomeomorph.image_frontier]
    exact mem_image_of_mem _ p.onBoundary

theorem allPlacedBoundary {D : Three} (c : Placement) (x : Plane) (i : Fin 3)
    (h : i ∈ actualOwners D c x) :
    ∃ p : IntrinsicPoint D, p.owner = i ∧ physical c p = x := by
  rw [mem_actualOwners] at h
  cases c
  · exact ⟨⟨i,x,h⟩,rfl,rfl⟩
  · change x ∈ frontier ((D.motion i).toHomeomorph '' D.pieces i) at h
    rw [← (D.motion i).toHomeomorph.image_frontier] at h
    obtain ⟨y,hy,hxy⟩ := h
    exact ⟨⟨i,y,hy⟩,rfl,hxy⟩

theorem physical_same_owner_injective {D : Three} {p q : IntrinsicPoint D}
    (c : Placement) (ho : p.owner = q.owner) (hp : physical c p = physical c q) :
    p = q := by
  rcases p with ⟨i,x,hx⟩
  rcases q with ⟨j,y,hy⟩
  change i = j at ho
  subst j
  have he : x = y := by
    cases c
    · exact hp
    · exact (D.motion i).injective hp
  subst y
  rfl

/-- A finite closed cover cannot leave a point with a unique owner
on an interior boundary. -/
theorem unique_owner_interior {D : Three} {c : Placement} {x : Plane} {i : Fin 3}
    (hx : x ∈ interior (outerRegion c)) (_hi : x ∈ D.placed c i)
    (hn : ∀ j, j ≠ i → x ∉ D.placed c j) :
    x ∈ interior (D.placed c i) := by
  let U : Set Plane := interior (outerRegion c) ∩
    ⋂ j : {j : Fin 3 // j ≠ i}, (D.placed c j.val)ᶜ
  have hU : IsOpen U := isOpen_interior.inter
    (isOpen_iInter_of_finite fun j => (placedClosed D c j.val).isOpen_compl)
  have hxU : x ∈ U := ⟨hx, mem_iInter.mpr fun j => hn j.val j.property⟩
  have hsub : U ⊆ D.placed c i := by
    rintro y ⟨hy, hny⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((placedCover D c).ge (interior_subset hy))
    by_cases hji : j = i
    · subst j
      exact hj
    · exact False.elim ((mem_iInter.mp hny ⟨j,hji⟩) hj)
  exact hU.subset_interior_iff.mpr hsub hxU

theorem owners_card_le_three (D : Three) (c : Placement) (x : Plane) :
    (actualOwners D c x).card ≤ 3 := by
  simpa using Finset.card_le_univ (actualOwners D c x)

theorem three_owners_card {D : Three} {c : Placement} {x : Plane}
    {i j k : Fin 3} (hi : i ∈ actualOwners D c x)
    (hj : j ∈ actualOwners D c x) (hk : k ∈ actualOwners D c x)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (actualOwners D c x).card = 3 := by
  classical
  have hsub : ({i,j,k} : Finset (Fin 3)) ⊆ actualOwners D c x := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
  have hc : ({i,j,k} : Finset (Fin 3)).card = 3 := by
    simp [hij,hik,hjk]
  have hle := Finset.card_le_card hsub
  rw [hc] at hle
  exact le_antisymm (owners_card_le_three D c x) hle

theorem actualMark_of_three_owners {D : Three} {c : Placement} {x : Plane}
    (h : (actualOwners D c x).card = 3) : ActualMark D c x := by
  have hn : (actualOwners D c x).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := hn
  have hx := placedSubset D c i
    (frontierPlacedSubset D c i ((mem_actualOwners D c x i).mp hi))
  by_cases hI : x ∈ interior (outerRegion c)
  · exact Or.inr (Or.inr ⟨hI,h⟩)
  · have hf : x ∈ frontier (outerRegion c) := by
      rw [(outerClosed D c).frontier_eq]
      exact ⟨hx,hI⟩
    exact Or.inr (Or.inl ⟨hf,by omega⟩)

/-- Local uniqueness is derived from actual mark membership and the
three physical owner labels. It is not an extra topological assumption. -/
theorem localUnique_of_markExact {D : Three} {J : Incidence D}
    (markExact : ∀ c (p : IntrinsicPoint D),
      p.point ∈ J.marks c p.owner ↔ ActualMark D c (physical c p))
    (c : Placement) (p q r : IntrinsicPoint D)
    (hm : p.point ∉ J.marks c p.owner)
    (hpq : p.owner ≠ q.owner) (hpr : p.owner ≠ r.owner)
    (heq : physical c p = physical c q) (her : physical c p = physical c r) :
    q = r := by
  by_cases hqr : q.owner = r.owner
  · exact physical_same_owner_injective c hqr (heq.symm.trans her)
  · have hq : q.owner ∈ actualOwners D c (physical c p) :=
      by rw [heq]; exact actualBoundary c q
    have hr : r.owner ∈ actualOwners D c (physical c p) :=
      by rw [her]; exact actualBoundary c r
    exact False.elim (hm ((markExact c p).mpr
      (actualMark_of_three_owners
        (three_owners_card (actualBoundary c p) hq hr hpq hpr hqr))))

/-- Existence of an actual first exit at any positive radius not exceeding
the end distance. Compactness and the intermediate value theorem handle
arbitrary oscillations of the arc. -/
theorem firstExit_exists (a : Arc) {r : ℝ} (hr : 0 < r)
    (hrend : r ≤ dist a.finish a.start) : Nonempty (FirstExit a r) := by
  classical
  let f : ℝ → ℝ := fun t =>
    if ht : t ∈ I then dist (a.point ⟨t,ht⟩) a.start else 0
  have hf (t : ℝ) (ht : t ∈ I) : f t = dist (a.point ⟨t,ht⟩) a.start :=
    dif_pos ht
  have hc : ContinuousOn f I := by
    rw [continuousOn_iff_continuous_restrict]
    have he : Set.restrict I f = fun t : ↥I => dist (a.point t) a.start := by
      funext t
      exact hf t t.property
    rw [he]
    exact a.continuous.dist continuous_const
  have h0 : f 0 = 0 := by
    rw [hf 0 Schoenflies.zero_mem_I]
    exact dist_self _
  have h1 : f 1 = dist a.finish a.start := hf 1 Schoenflies.one_mem_I
  let H : Set ℝ := I ∩ f ⁻¹' {r}
  have hH : IsCompact H := Schoenflies.isCompact_I.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hHn : H.Nonempty := by
    have hr' : r ∈ Icc (f 0) (f 1) := ⟨by rw [h0]; exact hr.le, by rwa [h1]⟩
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc hr'
    exact ⟨t, ht, he⟩
  obtain ⟨t,ht⟩ := hH.exists_isLeast hHn
  have hhit : f t = r := ht.1.2
  refine ⟨⟨⟨t,ht.1.1⟩,hr,?_,?_⟩⟩
  · rw [← hf t ht.1.1]
    exact hhit
  · intro s hst
    rw [← hf s s.property]
    by_contra hn
    have hr' : r ∈ Icc (f 0) (f s) :=
      ⟨by rw [h0]; exact hr.le, le_of_not_gt hn⟩
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc s.property.1
      (hc.mono (Icc_subset_Icc le_rfl s.property.2)) hr'
    have hm : u ∈ H := ⟨⟨hu.1,hu.2.trans s.property.2⟩, he⟩
    exact (not_lt_of_ge (ht.2 hm)) (hu.2.trans_lt hst)

theorem firstExit_parameter_unique {a : Arc} {r : ℝ} (E F : FirstExit a r) :
    E.parameter = F.parameter := by
  rcases lt_trichotomy E.parameter F.parameter with h | h | h
  · have hh := F.earlier E.parameter h
    rw [E.distance] at hh
    exact (lt_irrefl r hh).elim
  · exact h
  · have hh := E.earlier F.parameter h
    rw [F.distance] at hh
    exact (lt_irrefl r hh).elim

theorem firstExit_point_unique {a : Arc} {r : ℝ} (E F : FirstExit a r) :
    E.point = F.point := congrArg a.point (firstExit_parameter_unique E F)

theorem firstExit_ne_start {a : Arc} {r : ℝ} (E : FirstExit a r) :
    E.point ≠ a.start := by
  intro h
  have hd : dist E.point a.start = r := E.distance
  rw [h,dist_self] at hd
  exact (ne_of_gt E.radius_pos) hd.symm

def motionArc (g : Plane ≃ᵢ Plane) (a : Arc) : Arc :=
  ⟨g ∘ a.point, g.isometry.continuous.comp a.continuous, g.injective.comp a.injective⟩

/-- First exit commutes with the actual rigid motion, including reflections. -/
def motionFirstExit {a : Arc} {r : ℝ} (g : Plane ≃ᵢ Plane)
    (E : FirstExit a r) : FirstExit (motionArc g a) r where
  parameter := E.parameter
  radius_pos := E.radius_pos
  distance := by
    change dist (g (a.point E.parameter)) (g a.start) = r
    rw [g.isometry.dist_eq]
    exact E.distance
  earlier := by
    intro t ht
    change dist (g (a.point t)) (g a.start) < r
    rw [g.isometry.dist_eq]
    exact E.earlier t ht

theorem motionFirstExit_point {a : Arc} {r : ℝ} (g : Plane ≃ᵢ Plane)
    (E : FirstExit a r) : (motionFirstExit g E).point = g E.point := rfl

end CurvedDudeney.Alpha
