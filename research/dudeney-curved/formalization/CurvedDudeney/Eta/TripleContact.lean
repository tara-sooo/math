import CurvedDudeney.Eta
import CurvedDudeney.Alpha.Transport
import Schoenflies.Graph.K33Land

set_option autoImplicit false
noncomputable section

namespace CurvedDudeney.Eta

open Set Metric unitInterval

/-- The actual closed Jordan cell is carried from the closed unit disk
by an ambient homeomorphism. No measure statement about that map is used. -/
theorem jordan_disk_frame {P : Set Plane} (hP : IsJordanPiece P) :
    ∃ H : Plane ≃ₜ Plane, H '' closedBall (0 : Plane) 1 = P := by
  obtain ⟨C, hC, rfl⟩ := hP
  obtain ⟨e⟩ := (Alpha.jordanCurve_iff_upstream.mp hC).modelCurve_homeomorph
  let E : ↥(sphere (0 : Plane) 1) ≃ₜ ↥C := Alpha.modelSphere.symm.trans e
  have hS : IsJordanCurve (sphere (0 : Plane) 1) :=
    ⟨Subtype.val, continuous_subtype_val, Subtype.val_injective, Subtype.range_coe⟩
  obtain ⟨H, hH⟩ := Alpha.extend_boundary hS hC E
  have hImage : H '' sphere (0 : Plane) 1 = C := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hH ⟨z, hz⟩]
      exact (E ⟨z, hz⟩).property
    · intro hx
      let z := E.symm ⟨x, hx⟩
      refine ⟨z, z.property, ?_⟩
      have he := hH z
      rw [E.apply_symm_apply] at he
      exact he
  have hBall : closedBall (0 : Plane) 1 =
      sphere (0 : Plane) 1 ∪ jordanInside (sphere (0 : Plane) 1) := by
    have hc : Convex ℝ (closedBall (0 : Plane) 1) := convex_closedBall _ _
    have hk : IsCompact (closedBall (0 : Plane) 1) := isCompact_closedBall _ _
    have hn : (interior (closedBall (0 : Plane) 1)).Nonempty :=
      ⟨0, ball_subset_interior_closedBall (mem_ball_self (by norm_num))⟩
    have hi := convex_jordanInside_eq hc hk hn
    rw [frontier_closedBall (0 : Plane) one_ne_zero] at hi
    rw [hi, ← frontier_closedBall (0 : Plane) one_ne_zero, frontier, hk.isClosed.closure_eq]
    exact (Set.sdiff_union_of_subset interior_subset).symm
  refine ⟨H, ?_⟩
  rw [hBall, image_union, Alpha.homeomorph_image_inside, hImage]

/-- The preimage of a boundary point under a disk frame has norm one. -/
theorem disk_frame_boundary {P : Set Plane} (H : Plane ≃ₜ Plane)
    (hH : H '' closedBall (0 : Plane) 1 = P) {x : Plane}
    (hx : x ∈ P) (hn : x ∉ interior P) : ‖H.symm x‖ = 1 := by
  have hz : H.symm x ∈ closedBall (0 : Plane) 1 := by
    obtain ⟨z,hz,he⟩ := hH.symm ▸ hx
    rwa [← he, H.symm_apply_apply]
  have hi : H.symm x ∉ interior (closedBall (0 : Plane) 1) := by
    intro hi
    apply hn
    rw [← hH, ← H.image_interior]
    exact ⟨H.symm x,hi,H.apply_symm_apply x⟩
  rw [interior_closedBall (0 : Plane) one_ne_zero] at hi
  change dist (H.symm x) 0 ≤ 1 at hz
  change ¬ dist (H.symm x) 0 < 1 at hi
  rw [dist_zero_right] at hz hi
  exact le_antisymm hz (le_of_not_gt hi)

/-- Radial spokes in the disk frame have all but their final point in the
actual interior. -/
def spoke (H : Plane ≃ₜ Plane) (y : Plane) (t : ℝ) : Plane :=
  H (t • H.symm y)

theorem spoke_arc (H : Plane ≃ₜ Plane) (y : Plane) (hy : ‖H.symm y‖ = 1) :
    Schoenflies.IsArcBetween (spoke H y '' I) (H 0) y := by
  refine ⟨spoke H y, ?_, ?_, rfl, ?_, ?_⟩
  · unfold spoke
    exact (H.continuous.comp (continuous_id.smul continuous_const)).continuousOn
  · intro t ht u hu he
    have hh := congrArg norm (H.injective he)
    change ‖t • H.symm y‖ = ‖u • H.symm y‖ at hh
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ht.1, abs_of_nonneg hu.1, hy, mul_one, mul_one] at hh
    exact hh
  · simp [spoke]
  · simp [spoke]

theorem spoke_mem {P : Set Plane} (H : Plane ≃ₜ Plane)
    (hH : H '' closedBall (0 : Plane) 1 = P) (y : Plane) (hy : ‖H.symm y‖ = 1)
    {t : ℝ} (ht : t ∈ I) : spoke H y t ∈ P := by
  rw [← hH]
  refine ⟨t • H.symm y, ?_, rfl⟩
  change dist (t • H.symm y) 0 ≤ 1
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hy, mul_one]
  exact ht.2

theorem spoke_interior {P : Set Plane} (H : Plane ≃ₜ Plane)
    (hH : H '' closedBall (0 : Plane) 1 = P) (y : Plane) (hy : ‖H.symm y‖ = 1)
    {t : ℝ} (ht : t ∈ I) (ht' : t < 1) : spoke H y t ∈ interior P := by
  rw [← hH, ← H.image_interior]
  refine ⟨t • H.symm y, ball_subset_interior_closedBall ?_, rfl⟩
  change dist (t • H.symm y) 0 < 1
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hy, mul_one]
  exact ht'

theorem no_three_common_points (P : Fin 3 → Set Plane)
    (hP : ∀ i, IsJordanPiece (P i))
    (hd : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (y : Fin 3 → Plane) (hy : Function.Injective y)
    (hm : ∀ i j, y j ∈ P i) : False := by
  have hreg (i : Fin 3) : closure (interior (P i)) = P i :=
    (Alpha.jordanPieceTopology _ (hP i)).2.2.2.1
  have hdis {i j : Fin 3} (hij : i ≠ j) :
      Disjoint (interior (P i)) (P j) :=
    Alpha.interior_disjoint_closed (hreg j) (hd hij)
  have hyn (i j : Fin 3) : y j ∉ interior (P i) := by
    intro h
    have hn : i ≠ i + 1 := by
      fin_cases i <;> decide
    exact Set.disjoint_left.mp (hdis hn) h (hm (i+1) j)
  choose H hH using fun i => jordan_disk_frame (hP i)
  have hnorm (i j : Fin 3) : ‖(H i).symm (y j)‖ = 1 :=
    disk_frame_boundary (H i) (hH i) (hm i j) (hyn i j)
  let x : Fin 3 → Plane := fun i => H i 0
  have hxi (i : Fin 3) : x i ∈ interior (P i) := by
    have h := spoke_interior (H i) (hH i) (y 0) (hnorm i 0)
      Schoenflies.zero_mem_I (by norm_num)
    simpa [spoke,x] using h
  let A : Fin 3 → Fin 3 → Set Plane := fun i j => spoke (H i) (y j) '' I
  apply Graph.IsArcK33.elim (x := x) (y := y) (P := A)
  refine ⟨fun i j => spoke_arc (H i) (y j) (hnorm i j), ?_, hy, ?_, ?_⟩
  · intro i j he
    by_contra hn
    exact Set.disjoint_left.mp (hd hn) (hxi i) (he.symm ▸ hxi j)
  · intro i j he
    exact hyn i j (he ▸ hxi i)
  · intro i j k l hne z hz
    obtain ⟨⟨t,ht,htz⟩,⟨u,hu,huz⟩⟩ := hz
    have he : spoke (H i) (y j) t = spoke (H k) (y l) u := htz.trans huz.symm
    by_cases hik : i = k
    · subst k
      have hjl : j ≠ l := fun h => hne (by rw [h])
      have hs : t • (H i).symm (y j) = u • (H i).symm (y l) := (H i).injective he
      have hh := congrArg norm hs
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ht.1, abs_of_nonneg hu.1, hnorm i j, hnorm i l, mul_one, mul_one] at hh
      have ht0 : t = 0 := by
        by_contra hn
        rw [← hh] at hs
        have hc := congrArg (fun v : Plane => t⁻¹ • v) hs
        simp only [smul_smul, inv_mul_cancel₀ hn, one_smul] at hc
        exact hjl (hy ((H i).symm.injective hc))
      have hz' : z = x i := by rw [← htz, ht0]; simp [spoke,x]
      exact ⟨Or.inl hz',Or.inl hz'⟩
    · have hti : t = 1 := by
        by_contra hn
        have hti' : t < 1 := lt_of_le_of_ne ht.2 hn
        have h1 := spoke_interior (H i) (hH i) (y j) (hnorm i j) ht hti'
        have h2 := spoke_mem (H k) (hH k) (y l) (hnorm k l) hu
        exact Set.disjoint_left.mp (hdis hik) h1 (he.symm ▸ h2)
      have hui : u = 1 := by
        by_contra hn
        have hui' : u < 1 := lt_of_le_of_ne hu.2 hn
        have h1 := spoke_interior (H k) (hH k) (y l) (hnorm k l) hu hui'
        have h2 := spoke_mem (H i) (hH i) (y j) (hnorm i j) ht
        exact Set.disjoint_left.mp (hdis (fun he => hik he.symm)) h1 (he ▸ h2)
      have hz1 : z = y j := by rw [← htz, hti]; simp [spoke]
      have hz2 : z = y l := by rw [← huz, hui]; simp [spoke]
      exact ⟨Or.inr hz1, Or.inr hz2⟩

/-- Triple contacts have at most two points. The explicit two-element
containment is sufficient for finiteness and null measure. -/
theorem triple_contact_finite (P : Fin 3 → Set Plane)
    (hP : ∀ i, IsJordanPiece (P i))
    (hd : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    (⋂ i, P i).Finite := by
  classical
  let S := ⋂ i, P i
  change S.Finite
  by_cases hS : S.Nonempty
  · obtain ⟨a,ha⟩ := hS
    by_cases hB : (S \ {a}).Nonempty
    · obtain ⟨b,hb⟩ := hB
      have hab : a ≠ b := fun he => hb.2 (by simp [he])
      apply (Set.finite_singleton a |>.insert b).subset
      intro z hz
      by_contra hn
      have hza : z ≠ a := fun he => hn (by simp [he])
      have hzb : z ≠ b := fun he => hn (by simp [he])
      let y : Fin 3 → Plane := ![a,b,z]
      have hy : Function.Injective y := by
        intro i j he
        fin_cases i <;> fin_cases j <;> simp_all [y, eq_comm]
      have hm : ∀ i j, y j ∈ P i := by
        intro i j
        fin_cases j
        · exact mem_iInter.mp ha i
        · exact mem_iInter.mp hb.1 i
        · exact mem_iInter.mp hz i
      exact no_three_common_points P hP hd y hy hm
    · apply (Set.finite_singleton a).subset
      intro z hz
      by_contra hn
      exact hB ⟨z,hz,hn⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    exact Set.finite_empty

#print axioms triple_contact_finite

end CurvedDudeney.Eta
