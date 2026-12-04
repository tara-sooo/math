import CurvedDudeney.Alpha
import CurvedDudeney.Alpha.Disk
import CurvedDudeney.IncidenceGeometry

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set
open unitInterval

/-- Homeomorphic transport of the upstream arc, without any polygonality premise. -/
theorem arcBetween_image (H : Plane ≃ₜ Plane) {A : Set Plane} {p q : Plane}
    (h : Schoenflies.IsArcBetween A p q) :
    Schoenflies.IsArcBetween (H '' A) (H p) (H q) := by
  obtain ⟨f, hc, hi, hr, hp, hq⟩ := h
  refine ⟨H ∘ f, H.continuous.comp_continuousOn hc, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb he
    exact hi ha hb (H.injective he)
  · rw [image_comp, hr]
  · exact congrArg H hp
  · exact congrArg H hq

theorem curve_image (H : Plane ≃ₜ Plane) {C : Set Plane}
    (h : IsJordanCurve C) : IsJordanCurve (H '' C) := by
  obtain ⟨f, hc, hi, rfl⟩ := h
  exact ⟨H ∘ f, H.continuous.comp hc, H.injective.comp hi, range_comp H f⟩

theorem inside_image (H : Plane ≃ₜ Plane) (C : Set Plane) :
    H '' Schoenflies.inside C = Schoenflies.inside (H '' C) :=
  homeomorph_image_inside H C

/-- General labelled crosscut theorem. Straightening is only an intermediate
homeomorphism; the two cells and their boundaries are in the original plane. -/
theorem arbitrary_crosscut_regions {C P A B : Set Plane} {p q : Plane}
    (hC : IsJordanCurve C) (hP : Schoenflies.IsArcBetween P p q)
    (hp : p ∈ C) (hq : q ∈ C)
    (hin : P \ {p, q} ⊆ Schoenflies.inside C)
    (hAB : Schoenflies.IsCutPair C p q A B) :
    Schoenflies.inside C \ P =
      Schoenflies.inside (A ∪ P) ∪ Schoenflies.inside (B ∪ P) ∧
    Disjoint (Schoenflies.inside (A ∪ P)) (Schoenflies.inside (B ∪ P)) ∧
    (Schoenflies.inside (A ∪ P)).Nonempty ∧
    (Schoenflies.inside (B ∪ P)).Nonempty ∧
    (∀ z ∈ Schoenflies.inside (A ∪ P),
      connectedComponentIn (Schoenflies.inside C \ P) z =
        Schoenflies.inside (A ∪ P)) ∧
    (∀ z ∈ Schoenflies.inside (B ∪ P),
      connectedComponentIn (Schoenflies.inside C \ P) z =
        Schoenflies.inside (B ∪ P)) ∧
    closure (Schoenflies.inside (A ∪ P)) ∩ C = A ∧
    closure (Schoenflies.inside (B ∪ P)) ∩ C = B := by
  have hmeet (z : Plane) (hz : z ∈ P) (hc : z ∈ C) : z = p ∨ z = q := by
    by_contra hn
    exact (hin ⟨hz, by simpa only [mem_insert_iff, mem_singleton_iff] using hn⟩).1 hc
  obtain ⟨H, hH⟩ := straighten_arc hP hAB.fst.reverse
    (fun z hz ha => hmeet z hz (hAB.fst_subset ha))
  have hpoly : Schoenflies.IsPolygonal (H '' P) := by
    rw [hH, Schoenflies.sideBottom]
    exact Schoenflies.isPolygonal_segment _ _
  have hcross : Schoenflies.IsCrosscut (H '' C) (H '' P) (H p) (H q) := by
    refine ⟨jordanCurve_iff_upstream.mp (curve_image H hC), arcBetween_image H hP,
      hpoly, mem_image_of_mem H hp, mem_image_of_mem H hq, ?_⟩
    rw [← image_pair H p q, ← image_sdiff H.injective, ← inside_image]
    exact image_mono hin
  have hpair : Schoenflies.IsCutPair (H '' C) (H p) (H q) (H '' A) (H '' B) := by
    refine ⟨arcBetween_image H hAB.fst, arcBetween_image H hAB.snd, ?_, ?_⟩
    · rw [← image_union, hAB.union_eq]
    · rw [← image_inter H.injective, hAB.inter_eq, image_pair]
  obtain ⟨hcover, hd, hneA, hneB, _, hcompA, hcompB, _, hclA, hclB⟩ :=
    Schoenflies.crosscut_theorem hcross hpair
  have hI : H '' (Schoenflies.inside C \ P) =
      Schoenflies.inside (H '' C) \ H '' P := by
    rw [image_sdiff H.injective, inside_image]
  have hA : H '' Schoenflies.inside (A ∪ P) =
      Schoenflies.inside (H '' A ∪ H '' P) := by
    rw [inside_image, image_union]
  have hB : H '' Schoenflies.inside (B ∪ P) =
      Schoenflies.inside (H '' B ∪ H '' P) := by
    rw [inside_image, image_union]
  have hc : Schoenflies.inside C \ P =
      Schoenflies.inside (A ∪ P) ∪ Schoenflies.inside (B ∪ P) := by
    apply (image_eq_image H.injective).mp
    rw [hI, image_union, hA, hB]
    exact hcover
  have hsubA : Schoenflies.inside (A ∪ P) ⊆ Schoenflies.inside C \ P := by
    rw [hc]
    exact subset_union_left
  have hsubB : Schoenflies.inside (B ∪ P) ⊆ Schoenflies.inside C \ P := by
    rw [hc]
    exact subset_union_right
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    intro z hz hz'
    exact disjoint_left.mp hd (by rw [← hA]; exact mem_image_of_mem H hz)
      (by rw [← hB]; exact mem_image_of_mem H hz')
  · rw [← hA] at hneA
    obtain ⟨_, z, hz, _⟩ := hneA
    exact ⟨z, hz⟩
  · rw [← hB] at hneB
    obtain ⟨_, z, hz, _⟩ := hneB
    exact ⟨z, hz⟩
  · intro z hz
    apply (image_eq_image H.injective).mp
    rw [H.image_connectedComponentIn (hsubA hz), hI, hA]
    exact hcompA (H z) (by rw [← hA]; exact mem_image_of_mem H hz)
  · intro z hz
    apply (image_eq_image H.injective).mp
    rw [H.image_connectedComponentIn (hsubB hz), hI, hB]
    exact hcompB (H z) (by rw [← hB]; exact mem_image_of_mem H hz)
  · apply (image_eq_image H.injective).mp
    rw [image_inter H.injective, H.image_closure, hA]
    exact hclA
  · apply (image_eq_image H.injective).mp
    rw [image_inter H.injective, H.image_closure, hB]
    exact hclB

/-- A Jordan piece is exactly the closure of the inside of its own frontier. -/
theorem piece_frontier_inside {X : Set Plane} (h : IsJordanPiece X) :
    X = frontier X ∪ Schoenflies.inside (frontier X) ∧
      interior X = Schoenflies.inside (frontier X) := by
  obtain ⟨C, hC, rfl⟩ := h
  rw [jordanInside_eq_upstream, frontier_closedCell (jordan_separates hC),
    interior_closedCell (jordan_separates hC)]
  exact ⟨rfl, rfl⟩

/-- An actual arbitrary crosscut of a closed Jordan piece gives a Split,
with the original carrier as the entire intersection of the two cells. -/
theorem split_of_crosscut {X : Set Plane} (hX : IsJordanPiece X) (K : Crosscut X) :
    ∃ S : Split X, S.cut = K := by
  let C := frontier X
  let P := K.arc.carrier
  have hC : IsJordanCurve C := (jordanPieceTopology X hX).2.2.2.2
  have hXeq : X = C ∪ Schoenflies.inside C := (piece_frontier_inside hX).1
  have hInt : interior X = Schoenflies.inside C := (piece_frontier_inside hX).2
  have hin : P \ {K.arc.start, K.arc.finish} ⊆ Schoenflies.inside C := by
    rw [← hInt]
    exact K.inside
  obtain ⟨A, B, hab⟩ := Schoenflies.exists_isCutPair
    (jordanCurve_iff_upstream.mp hC) K.startOn K.finishOn (arc_start_ne_finish K.arc)
  have hP := arc_upstream K.arc
  have hmeet (z : Plane) (hz : z ∈ P) (hc : z ∈ C) :
      z = K.arc.start ∨ z = K.arc.finish := by
    by_contra hn
    exact (hin ⟨hz, by simpa only [mem_insert_iff, mem_singleton_iff] using hn⟩).1 hc
  have hJA : IsJordanCurve (A ∪ P) :=
    jordanCurve_iff_upstream.mpr (Schoenflies.IsJordanCurve.of_two_arcs
      hab.fst hP.reverse (fun z hz hz' => hmeet z hz' (hab.fst_subset hz)))
  have hJB : IsJordanCurve (B ∪ P) :=
    jordanCurve_iff_upstream.mpr (Schoenflies.IsJordanCurve.of_two_arcs
      hab.snd hP.reverse (fun z hz hz' => hmeet z hz' (hab.snd_subset hz)))
  let U := Schoenflies.inside (A ∪ P)
  let V := Schoenflies.inside (B ∪ P)
  obtain ⟨hc, hd, _, _, _, _, _, _⟩ :=
    arbitrary_crosscut_regions hC hP K.startOn K.finishOn hin hab
  have hU : U ⊆ Schoenflies.inside C \ P := by
    rw [hc]
    exact subset_union_left
  have hV : V ⊆ Schoenflies.inside C \ P := by
    rw [hc]
    exact subset_union_right
  let L := (A ∪ P) ∪ U
  let R := (B ∪ P) ∪ V
  have hL : IsJordanPiece L := ⟨A ∪ P, hJA, rfl⟩
  have hR : IsJordanPiece R := ⟨B ∪ P, hJB, rfl⟩
  have hcover : L ∪ R = X := by
    ext z
    have hcz : z ∈ C ↔ z ∈ A ∨ z ∈ B := by
      rw [← hab.union_eq]
      rfl
    have hiz : z ∈ Schoenflies.inside C \ P ↔ z ∈ U ∨ z ∈ V := by
      rw [hc]
      rfl
    have hpz : z ∈ P → z ∈ X := by
      intro hz
      by_cases he : z ∈ ({K.arc.start, K.arc.finish} : Set Plane)
      · have he' : z = K.arc.start ∨ z = K.arc.finish := by simpa using he
        rcases he' with rfl | rfl
        · exact hXeq.ge (Or.inl K.startOn) 
        · exact hXeq.ge (Or.inl K.finishOn)
      · exact interior_subset (K.inside ⟨hz, he⟩)
    constructor
    · intro hz
      change ((z ∈ A ∨ z ∈ P) ∨ z ∈ U) ∨ ((z ∈ B ∨ z ∈ P) ∨ z ∈ V) at hz
      rcases hz with ((ha | hp) | hu) | ((hb | hp) | hv)
      · exact hXeq.ge (Or.inl (hab.fst_subset ha))
      · exact hpz hp
      · exact interior_subset (hInt.ge (hU hu).1)
      · exact hXeq.ge (Or.inl (hab.snd_subset hb))
      · exact hpz hp
      · exact interior_subset (hInt.ge (hV hv).1)
    · intro hz
      have hz' : z ∈ C ∪ Schoenflies.inside C := hXeq.le hz
      change ((z ∈ A ∨ z ∈ P) ∨ z ∈ U) ∨ ((z ∈ B ∨ z ∈ P) ∨ z ∈ V)
      rcases hz' with hzC | hzI
      · rcases hcz.mp hzC with ha | hb
        · exact Or.inl (Or.inl (Or.inl ha))
        · exact Or.inr (Or.inl (Or.inl hb))
      · by_cases hzP : z ∈ P
        · exact Or.inl (Or.inl (Or.inr hzP))
        · rcases hiz.mp ⟨hzI, hzP⟩ with hu | hv
          · exact Or.inl (Or.inr hu)
          · exact Or.inr (Or.inr hv)
  have hLInt : interior L = U := interior_closedCell (jordan_separates hJA)
  have hRInt : interior R = V := interior_closedCell (jordan_separates hJB)
  have hdis : Disjoint (interior L) (interior R) := by
    rw [hLInt, hRInt]
    exact hd
  have hLR : L ∩ R = P := by
    refine subset_antisymm ?_ (fun z hz => ⟨Or.inl (Or.inr hz), Or.inl (Or.inr hz)⟩)
    rintro z ⟨hzL, hzR⟩
    change (z ∈ A ∨ z ∈ P) ∨ z ∈ U at hzL
    change (z ∈ B ∨ z ∈ P) ∨ z ∈ V at hzR
    by_contra hn
    rcases hzL with (ha | hp) | hu
    · rcases hzR with (hb | hp) | hv
      · have he : z ∈ ({K.arc.start, K.arc.finish} : Set Plane) := hab.inter_eq ▸ (show z ∈ A ∩ B from ⟨ha,hb⟩)
        have he' : z = K.arc.start ∨ z = K.arc.finish := by simpa using he
        rcases he' with rfl | rfl
        · exact hn hP.left_mem
        · exact hn hP.right_mem
      · exact hn hp
      · exact (hV hv).1.1 (hab.fst_subset ha)
    · exact hn hp
    · rcases hzR with (hb | hp) | hv
      · exact (hU hu).1.1 (hab.snd_subset hb)
      · exact hn hp
      · exact disjoint_left.mp hd hu hv
  exact ⟨⟨K, L, R, hL, hR, hcover, hLR, hdis⟩, rfl⟩

end CurvedDudeney.Alpha
