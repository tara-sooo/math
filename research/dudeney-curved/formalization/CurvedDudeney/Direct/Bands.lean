import CurvedDudeney.Direct.Coordinates
import Mathlib.Data.Finset.Card

/-!
A band is an open interval in the coordinate of a single occurrence. Its
two endpoints need not themselves be states. No ordering of the carriers
or of the cuts is needed to count the complementary intervals.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct
open Set

structure Band (A : Type) where
  label : A
  lo : ℝ
  hi : ℝ

namespace Band
variable {A : Type} {P : A → ℝ → Prop} {G : Finset (Band A)} {g h : Band A}

def mid (g : Band A) := (g.lo + g.hi) / 2
def rad (g : Band A) := (g.hi - g.lo) / 2

theorem lo_eq (g : Band A) : g.mid - g.rad = g.lo := by unfold mid rad; linarith
theorem hi_eq (g : Band A) : g.mid + g.rad = g.hi := by unfold mid rad; linarith

def Has (g : Band A) (a : A) (z : ℝ) := g.label = a ∧ g.lo < z ∧ z < g.hi

structure Gap (P : A → ℝ → Prop) (g : Band A) : Prop where
  positive : g.lo < g.hi
  filled : ∀ z, g.lo < z → z < g.hi → P g.label z
  left : ¬ P g.label g.lo
  right : ¬ P g.label g.hi

structure Cover (P : A → ℝ → Prop) (G : Finset (Band A)) : Prop where
  gaps : ∀ g ∈ G, Gap P g
  covers : ∀ a z, P a z → ∃ g ∈ G, g.Has a z

theorem Gap.radius (hg : Gap P g) : 0 < g.rad := by
  unfold rad
  linarith [hg.positive]

theorem Gap.center (hg : Gap P g) : g.Has g.label g.mid := by
  unfold mid
  exact ⟨rfl, by linarith [hg.positive], by linarith [hg.positive]⟩

/-- An interval of regular points meeting a gap lies within its endpoints. -/
theorem Gap.bounds (hg : Gap P g) {a : A} {z l r : ℝ} (hit : g.Has a z)
    (hl : l < z) (hr : z < r) (fill : ∀ y, l < y → y < r → P a y) :
    g.lo ≤ l ∧ r ≤ g.hi := by
  obtain ⟨rfl, hx, hy⟩ := hit
  constructor
  · exact le_of_not_gt fun e => hg.left (fill _ e (lt_trans hx hr))
  · exact le_of_not_gt fun e => hg.right (fill _ (lt_trans hl hy) e)

/-- Two maximal intervals meeting at an interior point coincide. -/
theorem Gap.unique (hg : Gap P g) (hh : Gap P h) {a : A} {z : ℝ}
    (x : g.Has a z) (y : h.Has a z) : g = h := by
  obtain ⟨rfl, hx⟩ := x
  have e := y.1
  have u := hg.bounds ⟨rfl, hx⟩ y.2.1 y.2.2 (e ▸ hh.filled)
  have v := hh.bounds ⟨rfl, y.2⟩ hx.1 hx.2 (e.symm ▸ hg.filled)
  cases g
  cases h
  simp only [Band.mk.injEq]
  exact ⟨e.symm, le_antisymm u.1 v.1, le_antisymm v.2 u.2⟩

/-- Cutting at a point inside a gap replaces exactly that gap by two.
In particular a physical cut contributes one to the interval count. -/
theorem Cover.cut (H : Cover P G) (a : A) (z : ℝ) (hz : P a z) :
    ∃ F : Finset (Band A), Cover (fun b t => P b t ∧ (b, t) ≠ (a, z)) F ∧
      F.card = G.card + 1 := by
  classical
  obtain ⟨g, hg, rfl, l, r⟩ := H.covers a z hz
  have gg := H.gaps g hg
  let u : Band A := ⟨g.label, g.lo, z⟩
  let v : Band A := ⟨g.label, z, g.hi⟩
  have nu : u ∉ G := fun h => (H.gaps u h).right hz
  have nv : v ∉ G := fun h => (H.gaps v h).left hz
  have ne : u ≠ v := fun e => l.ne (congrArg Band.lo e)
  refine ⟨insert u (insert v (G.erase g)), ⟨?_, ?_⟩, ?_⟩
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_erase] at hw
    rcases hw with rfl | rfl | ⟨neq, hw⟩
    · exact ⟨l, fun t lt tz => ⟨gg.filled t lt (lt_trans tz r),
        fun eq => tz.ne (congrArg Prod.snd eq)⟩, fun h => gg.left h.1, fun h => h.2 rfl⟩
    · exact ⟨r, fun t zt tr => ⟨gg.filled t (lt_trans l zt) tr,
        fun eq => zt.ne (congrArg Prod.snd eq).symm⟩, fun h => h.2 rfl, fun h => gg.right h.1⟩
    · have gw := H.gaps w hw
      refine ⟨gw.positive, ?_, fun h => gw.left h.1, fun h => gw.right h.1⟩
      intro t ht ht'
      refine ⟨gw.filled t ht ht', fun eq => neq (gw.unique gg ?_ ⟨rfl, l, r⟩)⟩
      obtain ⟨ha, rfl⟩ := Prod.mk.inj eq
      exact ⟨ha, ht, ht'⟩
  · rintro b t ⟨h, ht⟩
    obtain ⟨w, hw, belongs⟩ := H.covers b t h
    by_cases eq : w = g
    · subst w
      obtain ⟨rfl, hl, hr⟩ := belongs
      rcases lt_or_gt_of_ne (show t ≠ z from fun e => ht (by rw [e])) with left | right
      · exact ⟨u, by simp, rfl, hl, left⟩
      · exact ⟨v, by simp, rfl, right, hr⟩
    · exact ⟨w, by simp [hw, eq], belongs⟩
  · have pos := Finset.card_pos.mpr ⟨g, hg⟩
    rw [Finset.card_insert_of_notMem (by simp [ne, nu]),
      Finset.card_insert_of_notMem (by simp [nv]), Finset.card_erase_of_mem hg]
    omega

end Band
end CurvedDudeney.Direct
