import CurvedDudeney.Direct
import Mathlib.Data.Fintype.Option

/-!
A partial overlap with an interior stop, followed by arithmetic tests.
These exercise the straight-segment and disk-count lemmas only.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Tests
open Lines Set

/-- In one placement all three segments are exterior. In the other,
the long segment is matched to its left and right halves separately. -/
private abbrev Strip := Option Bool

private def width : Strip → ℝ
  | none => 2
  | some _ => 1

private def offset : Strip → ℝ
  | some true => 1
  | _ => 0

private def sample : Lines Strip where
  length := width
  positive := by intro i; cases i <;> simp [width]
  outer := {(false, none), (false, some false), (false, some true)}
  aligned a b := a.1 = true ∧ ((a.2 = none ∧ b.2 ≠ none) ∨ (b.2 = none ∧ a.2 ≠ none))
  change a b := ⟨offset a.2 - offset b.2, false⟩
  identity := by intros; simp [Motion.eval]

private theorem position {x y : sample.Point} (h : overlap x y) :
    y.pos = offset x.label.2 - offset y.label.2 + x.pos := h.2.2.2

private theorem consistent : sample.Compatible := by
  constructor
  · intro x y h
    have eq := position h
    obtain ⟨s, ne, ⟨t, swapped⟩, _⟩ := h
    refine ⟨s.symm, Ne.symm ne, ⟨s.symm.trans t, Or.symm swapped⟩, ?_⟩
    change x.pos = offset y.label.2 - offset x.label.2 + y.pos
    linarith
  · intro x y z hy hz
    have ey := position hy
    have ez := position hz
    have side := hy.1.symm.trans hz.1
    have id : y.label.2 = z.label.2 := by
      have iy : 0 < y.pos ∧ y.pos < width y.label.2 := y.interior
      have iz : 0 < z.pos ∧ z.pos < width z.label.2 := z.interior
      rcases hy.2.2.1.2 with ⟨hx, ny⟩ | ⟨ly, hx⟩ <;>
        rcases hz.2.2.1.2 with ⟨hx', nz⟩ | ⟨lz, hx'⟩
      · cases a : y.label.2 with
        | none => exact False.elim (ny a)
        | some b =>
          cases c : z.label.2 with
          | none => exact False.elim (nz c)
          | some d =>
            rw [a] at ey iy
            rw [c] at ez iz
            cases b <;> cases d <;> simp [width, offset] at ey ez iy iz ⊢ <;> linarith
      · exact False.elim (hx' hx)
      · exact False.elim (hx hx')
      · exact ly.trans lz.symm
    have coord : y.pos = z.pos := by rw [ey, ez, id]
    have label := Prod.ext side id
    cases y
    cases z
    simp only [Point.mk.injEq]
    exact ⟨label, coord⟩
  · intro x y hout h
    have side : x.label.1 = true := h.2.2.1.1
    simp only [sample, Finset.mem_insert, Finset.mem_singleton] at hout
    rcases hout with e | e | e <;> rw [e] at side <;> contradiction

private def center : sample.Point := ⟨(true, none), 1, by
  change 0 < (1 : ℝ) ∧ (1 : ℝ) < 2
  constructor <;> linarith⟩

private theorem only_center : sample.stops ⊆ {center} := by
  rintro ⟨⟨b, i⟩, t, ht⟩ ⟨miss, inner⟩
  change 0 < t ∧ t < width i at ht
  cases b
  · exfalso
    apply inner
    rcases i with _ | (_ | _) <;> simp [sample]
  · cases i with
    | some j =>
      exfalso
      apply miss
      let y : sample.Point := ⟨(true, none), offset (some j) + t, by
        change 0 < _ ∧ _ < (2 : ℝ)
        cases j <;> simp [width, offset] at ht ⊢ <;> constructor <;> linarith⟩
      exact ⟨y, rfl, by simp [y], ⟨rfl, Or.inr ⟨rfl, by simp⟩⟩,
        by simp [sample, Motion.eval, y, offset]⟩
    | none =>
      simp only [width] at ht
      rcases lt_trichotomy t 1 with l | rfl | r
      · exfalso
        let y : sample.Point := ⟨(true, some false), t, ht.1, l⟩
        exact miss ⟨y, rfl, by simp [y], ⟨rfl, Or.inl ⟨rfl, by simp⟩⟩,
          by simp [sample, Motion.eval, y, offset]⟩
      · exact Set.mem_singleton _
      · exfalso
        let y : sample.Point := ⟨(true, some true), t - 1, by
          change 0 < _ ∧ _ < (1 : ℝ)
          constructor <;> linarith⟩
        exact miss ⟨y, rfl, by simp [y], ⟨rfl, Or.inl ⟨rfl, by simp⟩⟩,
          by simp [sample, Motion.eval, y, offset]; linarith⟩

/-- The three original exterior intervals force exactly one cut and two
pairs. This conclusion uses the pairing, not an assumed return time. -/
example : ∃ (F : Finset (Band (Label Strip))) (P : consistent.straight.Pairing F),
    Band.Cover (consistent.straight.points consistent.matching.regular) F ∧
      P.representatives.card = 2 ∧ F.card = 4 := by
  have fin := (Set.finite_singleton center).subset only_center
  obtain ⟨F, P, cover, count, le⟩ := consistent.finite_returns fin
  have small : fin.toFinset.card ≤ 1 := by
    classical
    have sub : fin.toFinset ⊆ {center} := by
      intro x hx
      exact Finset.mem_singleton.mpr (only_center (fin.mem_toFinset.mp hx))
    simpa using Finset.card_le_card sub
  have three : sample.outer.card = 3 := by decide
  have pairs := P.count
  exact ⟨F, P, cover, by omega, by omega⟩

end CurvedDudeney.Direct.Tests

/-!
Arithmetic tests only. These are not realizable dissections.
Row fields in order: rank, triangle tips, square tips, split square tips,
triangle flats, square flats, branches, added cuts.
-/
namespace CurvedDudeney.Direct.DiskCount.Tests

def y : Row := ⟨0,3,0,0,1,0,1,0⟩
def u : Row := ⟨0,0,2,0,1,2,0,0⟩
def z : Row := ⟨0,0,2,0,1,0,0,0⟩

example : Counts [y,⟨0,0,4,0,2,2,2,0⟩] 6 3 2 6 6 := by
  constructor
  · constructor
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl <;> constructor <;> decide
    all_goals decide
  all_goals decide

example : Counts [y,u,u] 7 3 4 6 8 := by
  constructor
  · constructor
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl <;> constructor <;> decide
    all_goals decide
  all_goals decide

/-- The numerical assumptions alone cannot eliminate the exceptional case. -/
example : Counts [z,z,⟨1,3,0,0,1,2,3,0⟩] 6 3 2 6 6 := by
  constructor
  · constructor
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl <;> constructor <;> decide
    all_goals decide
  all_goals decide

/-- Global k ≤ b, together with positive b whenever k is positive,
    does not imply the local injection bound. The middle row has k=2, b=1.
    This illustrates the distinction even with total t=3, s=4, and m=7. -/
def bad : Row := ⟨0,0,2,1,1,2,1,2⟩

example : total [y,bad,u] Row.k ≤ total [y,bad,u] Row.b ∧
    (0 < bad.k → 0 < bad.b) ∧ ¬ bad.k ≤ bad.b ∧
    bad.b + bad.split + 2 = bad.t + bad.s + bad.k + 2 * bad.rank ∧
    (2*(bad.t : Int) - 3*(bad.s : Int) + 6*((bad.ft : Int)-(bad.fs : Int))) % 12 = 0 ∧
    total [y,bad,u] Row.t = 3 ∧ total [y,bad,u] Row.s = 4 ∧
    2*7 + total [y,bad,u] Row.split + total [y,bad,u] Row.b =
         15 + total [y,bad,u] Row.k ∧ total [y,bad,u] Row.split = 1 := by decide

end CurvedDudeney.Direct.DiskCount.Tests
