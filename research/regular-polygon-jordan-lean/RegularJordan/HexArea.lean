import RegularJordan.UnitFrames
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! A strict, elementary area bound for the unit circumradius regular
hexagon. The middle rectangle alone gives equality at the undesired
threshold; the second, disjoint rectangle is deliberately retained. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.UnitFrames
open Set MeasureTheory
open scoped ENNReal

def box (a b c d : ℝ) : Set P := Icc a b ×ˢ Icc c d

theorem box_in_convex {K : Set P} (cv : Convex ℝ K) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (ac : (a,c) ∈ K) (ad : (a,d) ∈ K) (bc : (b,c) ∈ K) (bd : (b,d) ∈ K) :
    box a b c d ⊆ K := by
  have hs : ({a,b} : Set ℝ) ×ˢ ({c,d} : Set ℝ) ⊆ K := by
    rintro ⟨u,v⟩ ⟨h1,h2⟩
    rcases h1 with rfl|hu <;> rcases h2 with rfl|hv
    · exact ac
    · simpa only [show v=d from hv] using ad
    · simpa only [show u=b from hu] using bc
    · simpa only [show v=d from hv,show u=b from hu] using bd
  have he := convexHull_min hs cv
  simpa only [box,convexHull_prod,convexHull_pair,segment_eq_Icc hab,segment_eq_Icc hcd] using he

theorem box_volume (a b c d : ℝ) (hab : a ≤ b) :
    volume (box a b c d) = ENNReal.ofReal ((b-a)*(d-c)) := by
  rw [box,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

theorem hex_area_gt : ENNReal.ofReal h < volume (normalized 6) := by
  let A := box (-1/2) (1/2) (-h/2) (h/2)
  let B := box (5/8) (3/4) (-h/4) (h/4)
  have cv : Convex ℝ (normalized 6) := convex_convexHull _ _
  have vert (i : Fin 6) : base 6 i ∈ normalized 6 := subset_convexHull ℝ _ (mem_range_self i)
  rw [points6] at vert
  have u : (1,0) ∈ normalized 6 := vert 0
  have a : (1/2,h/2) ∈ normalized 6 := vert 1
  have b : (-1/2,h/2) ∈ normalized 6 := vert 2
  have c : (-1/2,-h/2) ∈ normalized 6 := vert 4
  have d : (1/2,-h/2) ∈ normalized 6 := vert 5
  have sa : A ⊆ normalized 6 :=
    box_in_convex cv (by norm_num) (by linarith [hpos]) c b d a
  have leftside (v : ℝ) (hv : -h/2 ≤ v) (hv' : v ≤ h/2) : (1/2,v) ∈ normalized 6 :=
    sa ⟨⟨by norm_num,le_rfl⟩,⟨hv,hv'⟩⟩
  have mid {v : ℝ} (hv : (1/2,v) ∈ normalized 6) : (3/4,v/2) ∈ normalized 6 := by
    have hm := cv (a := (1/2 : ℝ)) (b := (1/2 : ℝ)) hv u (by norm_num) (by norm_num) (by norm_num)
    convert hm using 1; apply Prod.ext <;> dsimp <;> ring
  have rb : box (1/2) (3/4) (-h/4) (h/4) ⊆ normalized 6 := by
    apply box_in_convex cv (by norm_num) (by linarith [hpos])
    · exact leftside _ (by linarith [hpos]) (by linarith [hpos])
    · exact leftside _ (by linarith [hpos]) (by linarith [hpos])
    · convert mid d using 1; apply Prod.ext <;> dsimp
      ring
    · convert mid a using 1; apply Prod.ext <;> dsimp
      ring
  have sb : B ⊆ normalized 6 := fun p hp => rb ⟨⟨le_trans (by norm_num : (1/2:ℝ)≤5/8) hp.1.1,hp.1.2⟩,hp.2⟩
  have hd : Disjoint A B := disjoint_left.mpr fun p ha hb =>
    (by norm_num : ¬(5/8:ℝ)≤1/2) (hb.1.1.trans ha.1.2)
  have mea : volume (A ∪ B) = volume A+volume B :=
    measure_union hd (measurableSet_Icc.prod measurableSet_Icc)
  rw [show volume A = ENNReal.ofReal h from by
        dsimp only [A]; rw [box_volume _ _ _ _ (by norm_num)]; congr 1; ring,
      show volume B = ENNReal.ofReal (h/16) from by
        dsimp only [B]; rw [box_volume _ _ _ _ (by norm_num)]; congr 1; ring,
      ← ENNReal.ofReal_add hpos.le (by linarith [hpos])] at mea
  exact (show ENNReal.ofReal h < ENNReal.ofReal (h+h/16) from
    (ENNReal.ofReal_lt_ofReal_iff (by linarith [hpos])).2 (by linarith [hpos])).trans_le
      (mea ▸ measure_mono (union_subset sa sb))

#print axioms hex_area_gt
end RegularJordan.UnitFrames
