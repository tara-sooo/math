import CurvedDudeney.Eta.TripleContact

set_option autoImplicit false
noncomputable section

namespace CurvedDudeney.Eta

open Set MeasureTheory Filter
open scoped ENNReal BigOperators

/-- The exceptional multiplicity-at-least-three set, for any finite family.
Each injective triple contributes a finite set, by the radial K3,3 argument. -/
def tripleOwners {k : ℕ} (P : Fin k → Set Plane) : Set Plane :=
  {x | ∃ a : Fin 3 → Fin k, Function.Injective a ∧ ∀ i, x ∈ P (a i)}

theorem tripleOwners_finite {k : ℕ} (P : Fin k → Set Plane)
    (hP : ∀ i, IsJordanPiece (P i))
    (hd : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    (tripleOwners P).Finite := by
  classical
  let S : (Fin 3 → Fin k) → Set Plane := fun a =>
    if Function.Injective a then ⋂ i, P (a i) else ∅
  have he : tripleOwners P = ⋃ a, S a := by
    ext x
    constructor
    · rintro ⟨a, ha, hx⟩
      exact mem_iUnion.mpr ⟨a, by simp [S, ha, hx]⟩
    · intro hx
      obtain ⟨a, ha⟩ := mem_iUnion.mp hx
      by_cases hi : Function.Injective a
      · exact ⟨a, hi, by simpa [S, hi] using ha⟩
      · simp [S, hi] at ha
  rw [he]
  apply Set.finite_iUnion
  intro a
  by_cases ha : Function.Injective a
  · have hf := triple_contact_finite (P ∘ a) (fun i => hP (a i))
      (fun i j hij => hd (fun he => hij (ha he)))
    simpa [S, ha, Function.comp_apply] using hf
  · simp [S, ha]

theorem tripleOwners_null {k : ℕ} (P : Fin k → Set Plane)
    (hP : ∀ i, IsJordanPiece (P i))
    (hd : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    volume (tripleOwners P) = 0 :=
  (tripleOwners_finite P hP hd).measure_zero volume

/-- Closed owners are locally exclusive: a sole owner of an interior point
of the covered set contains a whole ambient neighborhood of that point. -/
theorem sole_owner_interior {k : ℕ} (P : Fin k → Set Plane) {T : Set Plane}
    (hc : ∀ i, IsClosed (P i)) (cover : (⋃ i, P i) = T)
    {i : Fin k} {x : Plane} (hx : x ∈ interior T)
    (hn : ∀ j, j ≠ i → x ∉ P j) : x ∈ interior (P i) := by
  classical
  let U : Fin k → Set Plane := fun j => if j = i then univ else (P j)ᶜ
  let V := interior T ∩ ⋂ j, U j
  have ho : IsOpen V := isOpen_interior.inter (isOpen_iInter_of_finite (by
    intro j
    by_cases h : j = i
    · simp [U, h]
    · simpa [U, h] using (hc j).isOpen_compl))
  have hm : x ∈ V := by
    refine ⟨hx, mem_iInter.mpr ?_⟩
    intro j
    by_cases h : j = i
    · simp [U, h]
    · simpa [U, h] using hn j h
  have hs : V ⊆ P i := by
    intro z hz
    have hzT := interior_subset hz.1
    rw [← cover] at hzT
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzT
    by_cases h : j = i
    · rwa [h] at hj
    · have hnot : z ∉ P j := by simpa [U,h] using mem_iInter.mp hz.2 j
      exact (hnot hj).elim
  exact interior_maximal hs ho hm

/-- An indicator of the actual closed region plus an indicator of its
ambient interior, both with coefficient one half. Wild frontiers are retained. -/
def halfWeight (P : Set Plane) (x : Plane) : ℝ≥0∞ :=
  P.indicator (fun _ => (1/2 : ℝ≥0∞)) x +
    (interior P).indicator (fun _ => (1/2 : ℝ≥0∞)) x

theorem halfWeight_interior {P : Set Plane} {x : Plane} (hx : x ∈ interior P) :
    halfWeight P x = 1 := by
  rw [halfWeight, indicator_of_mem (interior_subset hx), indicator_of_mem hx]
  exact ENNReal.add_halves 1

theorem halfWeight_boundary {P : Set Plane} {x : Plane}
    (hx : x ∈ P) (hn : x ∉ interior P) : halfWeight P x = 1/2 := by
  simp [halfWeight, indicator_of_mem hx, indicator_of_notMem hn]

theorem halfWeight_outside {P : Set Plane} {x : Plane} (hx : x ∉ P) :
    halfWeight P x = 0 := by
  have hn : x ∉ interior P := fun h => hx (interior_subset h)
  simp [halfWeight, indicator_of_notMem hx, indicator_of_notMem hn]

theorem measurable_halfWeight {P : Set Plane} (hP : MeasurableSet P) :
    Measurable (halfWeight P) :=
  (measurable_const.indicator hP).add (measurable_const.indicator isOpen_interior.measurableSet)

/-- Pointwise sum away from the exterior frontier and triple contacts.
No assertion that any piece's own frontier has zero volume is needed. -/
theorem halfWeight_sum_point {k : ℕ} (P : Fin k → Set Plane) {T : Set Plane}
    (hP : ∀ i, IsJordanPiece (P i)) (hT : IsClosed T)
    (cover : (⋃ i, P i) = T)
    (hd : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    {x : Plane} (hxT : x ∉ frontier T) (hx3 : x ∉ tripleOwners P) :
    (∑ i, halfWeight (P i) x) = T.indicator (fun _ => (1 : ℝ≥0∞)) x := by
  classical
  have hsub (i : Fin k) : P i ⊆ T := by
    intro z hz
    rw [← cover]
    exact mem_iUnion.mpr ⟨i,hz⟩
  by_cases hx : x ∈ T
  · have hxi : x ∈ interior T := by
      by_contra hn
      apply hxT
      rw [frontier, hT.closure_eq]
      exact ⟨hx, hn⟩
    have hcov : x ∈ ⋃ i, P i := cover.symm ▸ hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hcov
    rw [indicator_of_mem hx]
    by_cases hInt : ∃ j, x ∈ interior (P j)
    · obtain ⟨j,hj⟩ := hInt
      have hz (l : Fin k) (hl : l ≠ j) : halfWeight (P l) x = 0 := by
        apply halfWeight_outside
        intro hm
        exact Set.disjoint_left.mp
          (Alpha.interior_disjoint_closed
            (Alpha.jordanPieceTopology _ (hP l)).2.2.2.1 (hd (Ne.symm hl))) hj hm
      rw [Finset.sum_eq_single j (fun l _ hl => hz l hl) (by simp)]
      exact halfWeight_interior hj
    · have hnot (j : Fin k) : x ∉ interior (P j) := fun hj => hInt ⟨j,hj⟩
      have hj : ∃ j : Fin k, j ≠ i ∧ x ∈ P j := by
        by_contra! hn
        exact hnot i (sole_owner_interior P
          (fun j => (Alpha.jordanPieceTopology _ (hP j)).1.isClosed) cover hxi hn)
      obtain ⟨j,hji,hj⟩ := hj
      have hz (l : Fin k) (hli : l ≠ i) (hlj : l ≠ j) : halfWeight (P l) x = 0 := by
        apply halfWeight_outside
        intro hm
        apply hx3
        let a : Fin 3 → Fin k := ![i,j,l]
        have ha : Function.Injective a := by
          intro u v huv
          fin_cases u <;> fin_cases v <;> simp_all [a, eq_comm]
        refine ⟨a,ha,?_⟩
        intro t
        fin_cases t
        · exact hi
        · exact hj
        · exact hm
      have hsum : (∑ l ∈ ({i,j} : Finset (Fin k)), halfWeight (P l) x) =
          ∑ l : Fin k, halfWeight (P l) x :=
        Finset.sum_subset (Finset.subset_univ _) (by
          intro l _ hl
          have hn : l ≠ i ∧ l ≠ j := by simpa using hl
          exact hz l hn.1 hn.2)
      rw [← hsum, Finset.sum_insert (by simpa using Ne.symm hji), Finset.sum_singleton,
        halfWeight_boundary hi (hnot i), halfWeight_boundary hj (hnot j)]
      exact ENNReal.add_halves 1
  · rw [indicator_of_notMem hx]
    apply Finset.sum_eq_zero
    intro i _
    exact halfWeight_outside (fun h => hx (hsub i h))

/-- Integrating the half weights gives the area of a covered polygon (or
any closed exterior region with null frontier). -/
theorem halfWeight_sum_integral {k : ℕ} (P : Fin k → Set Plane) {T : Set Plane}
    (hP : ∀ i, IsJordanPiece (P i)) (hT : IsClosed T)
    (hnull : volume (frontier T) = 0)
    (cover : (⋃ i, P i) = T)
    (hd : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    (∑ i, ∫⁻ x, halfWeight (P i) x) = volume T := by
  have ha : ∀ᵐ x ∂(volume : Measure Plane), x ∉ frontier T := by
    rw [ae_iff]
    change volume {x : Plane | ¬ x ∉ frontier T} = 0
    simpa only [Classical.not_not, Set.setOf_mem_eq] using hnull
  have hb : ∀ᵐ x ∂(volume : Measure Plane), x ∉ tripleOwners P := by
    exact (tripleOwners_finite P hP hd).countable.ae_notMem volume
  have he : (fun x => ∑ i, halfWeight (P i) x) =ᵐ[volume]
      T.indicator (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [ha,hb] with x hx hx3
    exact halfWeight_sum_point P hP hT cover hd hx hx3
  rw [← lintegral_finsetSum Finset.univ (fun i _ =>
    measurable_halfWeight (Alpha.jordanPieceTopology _ (hP i)).1.isClosed.measurableSet)]
  rw [lintegral_congr_ae he, lintegral_indicator_const hT.measurableSet, one_mul]

/-- Mazur-Ulam, orthogonal volume preservation, then translation invariance.
This includes orientation-reversing Euclidean isometries. -/
theorem motion_measurePreserving (g : Plane ≃ᵢ Plane) :
    MeasurePreserving g (volume : Measure Plane) volume := by
  have h := (measurePreserving_add_right (volume : Measure Plane) (g 0)).comp
    g.toRealLinearIsometryEquiv.measurePreserving
  have he : (fun x => g.toRealLinearIsometryEquiv x + g 0) = (g : Plane → Plane) := by
    funext x
    simp
  exact he ▸ h

theorem motion_volume (g : Plane ≃ᵢ Plane) {P : Set Plane} (hP : MeasurableSet P) :
    volume (g '' P) = volume P := by
  have hm := motion_measurePreserving g
  have hI : MeasurableSet (g '' P) := g.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hP
  have he := congrArg (fun m : Measure Plane => m (g '' P)) hm.map_eq
  rw [Measure.map_apply hm.measurable hI, Set.preimage_image_eq _ g.injective] at he
  exact he.symm

theorem halfWeight_integral_motion (g : Plane ≃ᵢ Plane) {P : Set Plane}
    (hP : IsClosed P) :
    (∫⁻ x, halfWeight (g '' P) x) = ∫⁻ x, halfWeight P x := by
  have hI : MeasurableSet (g '' P) := g.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hP.measurableSet
  have he : ∀ x, halfWeight (g '' P) (g x) = halfWeight P x := by
    intro x
    have h1 : g x ∈ g '' P ↔ x ∈ P := by simp
    have h2 : g x ∈ interior (g '' P) ↔ x ∈ interior P := by
      change g.toHomeomorph x ∈ interior (g.toHomeomorph '' P) ↔ _
      rw [← g.toHomeomorph.image_interior]
      simp
    classical
    by_cases hx : x ∈ interior P
    · exact (halfWeight_interior (h2.mpr hx)).trans (halfWeight_interior hx).symm
    · by_cases hp : x ∈ P
      · exact (halfWeight_boundary (h1.mpr hp) (fun hn => hx (h2.mp hn))).trans
          (halfWeight_boundary hp hx).symm
      · exact (halfWeight_outside (fun hn => hp (h1.mp hn))).trans
          (halfWeight_outside hp).symm
  have hm := (motion_measurePreserving g).lintegral_comp (measurable_halfWeight hI)
  simpa only [he] using hm.symm

/-- Area preservation for every finite number of Jordan pieces, provided only
that the two outer closed regions have null frontiers. -/
theorem jordan_dissection_volume {T S : Set Plane} {k : ℕ}
    (hT : IsClosed T) (hS : IsClosed S)
    (hT0 : volume (frontier T) = 0) (hS0 : volume (frontier S) = 0)
    (hD : JordanDissectsInto T S k) : volume T = volume S := by
  obtain ⟨P,g,hP,hC,hC',hd,hd'⟩ := hD
  have hP' (i : Fin k) : IsJordanPiece (g i '' P i) :=
    Alpha.jordanPiece_image (g i).toHomeomorph (hP i)
  have ha := halfWeight_sum_integral P hP hT hT0 hC hd
  have hb := halfWeight_sum_integral (fun i => g i '' P i) hP' hS hS0 hC' hd'
  calc
    volume T = ∑ i, ∫⁻ x, halfWeight (P i) x := ha.symm
    _ = ∑ i, ∫⁻ x, halfWeight (g i '' P i) x := by
      apply Finset.sum_congr rfl
      intro i _
      exact (halfWeight_integral_motion (g i)
        (Alpha.jordanPieceTopology _ (hP i)).1.isClosed).symm
    _ = volume S := hb

#print axioms jordan_dissection_volume

end CurvedDudeney.Eta
