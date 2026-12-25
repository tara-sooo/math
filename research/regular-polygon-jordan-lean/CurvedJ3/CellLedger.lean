import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Integer data of a complementary surface

Only facts supplied by §3 of the audited geometric proof are used below.
None of the structures in this file is a substitute definition of a Jordan
dissection.  In particular the extraction of these data is a separate theorem.
-/

namespace CurvedJ3.CellLedger

structure Cell where
  /-- Number of first-rim and second-rim original tips. -/
  r : ℕ
  v : ℕ
  /-- Physical resources in the two placements. -/
  p : ℕ
  q : ℕ
  /-- Total number of refined flat vertices in this component, on both rims. -/
  w : ℕ
  deriving DecidableEq, Repr

def Angle (m n : ℕ) (a : Cell) : Prop :=
  a.p * (m*n) + (2*a.r)*n = a.q * (m*n) + (2*a.v)*m

def BoundaryCount (a : Cell) := a.r + a.v + a.w
def Resource (a : Cell) := a.p + a.q
/-- Equivalent by EULER to a strictly negative Euler characteristic. -/
def Negative (a : Cell) : Prop := BoundaryCount a < Resource a

/-- Euler's formula supplies `BoundaryCount − Resource = 2χ`; a connected
compact surface with nonempty boundary has χ ≤ 1.  Each boundary visits a
refined vertex, and a tip-free component is not a disk (§3). -/
structure Valid (m n : ℕ) (a : Cell) : Prop where
  angle : Angle m n a
  bound : BoundaryCount a ≤ Resource a + 2
  parity : BoundaryCount a % 2 = Resource a % 2
  visit : 0 < BoundaryCount a
  tipFree : a.r + a.v = 0 → BoundaryCount a ≤ Resource a

def total (f : Cell → ℕ) (L : List Cell) : ℕ := (L.map f).sum
@[simp] theorem total_nil (f : Cell → ℕ) : total f [] = 0 := rfl
@[simp] theorem total_cons (f : Cell → ℕ) (a : Cell) (L : List Cell) :
    total f (a::L) = f a + total f L := rfl

private theorem pureRight {m n : ℕ} {a : Cell} (hm : 0 < m)
    (h : Angle m n a) (hr : a.r = 0) : n ∣ 2 * a.v := by
  have e : a.p*n = a.q*n+2*a.v := Nat.eq_of_mul_eq_mul_left hm (by
    have e := h
    simp only [Angle,hr,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at e
    calc m * (a.p * n) = a.p * (m * n) := by ring
         _ = a.q * (m*n) + 2*a.v*m := e
         _ = m * (a.q*n + 2*a.v) := by ring)
  exact (Nat.dvd_add_right (dvd_mul_left n a.q)).mp (e ▸ dvd_mul_left n a.p)

private theorem pureLeft {m n : ℕ} {a : Cell} (hn : 0 < n)
    (h : Angle m n a) (hv : a.v = 0) : m ∣ 2 * a.r := by
  have e : a.q*m = a.p*m+2*a.r := Nat.eq_of_mul_eq_mul_left hn (by
    have e := h.symm
    simp only [hv,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at e
    calc n * (a.q * m) = a.q * (m * n) := by ring
         _ = a.p * (m*n) + 2*a.r*n := e
         _ = n * (a.p*m + 2*a.r) := by ring)
  exact (Nat.dvd_add_right (dvd_mul_left m a.p)).mp (e ▸ dvd_mul_left m a.q)

private theorem notOneEach {m n : ℕ} {a : Cell} (hm : 3 ≤ m) (hmn : m < n)
    (h : Angle m n a) (hr : a.r=1) (hv : a.v=1) : False := by
  have e := congrArg (· % (m*n)) h
  simp only [hr,hv,Nat.mul_one,Nat.mul_add_mod_self_right] at e
  have h1 : 2*n < m*n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have e2 : 2*m < n*m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h2 : 2*m < m*n := by simpa [Nat.mul_comm] using e2
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e
  omega

/-- Compensate only the possible two-tip disk on one half of a square.
We count tip units rather than counting disk components. -/
def credit (m n r v : ℕ) : ℕ := (if m=4 then r else 0)+(if n=4 then v else 0)

private theorem justifyCredit {m n : ℕ} {a : Cell} (hm : 3 ≤ m)
    (hmn : m < n) (h : Angle m n a) (ht : 0 < a.r+a.v) :
    6 ≤ 2*(a.r+a.v)+credit m n a.r a.v := by
  by_cases hi : 3 ≤ a.r+a.v
  · omega
  have small : a.r + a.v ≤ 2 := by omega
  have posm : 0<m := by omega
  have posn : 0<n := by omega
  by_cases hr : a.r=0
  · have hp := pureRight posm h hr
    have hb := Nat.le_of_dvd (by omega : 0 < 2*a.v) hp
    have he : n=4 := by
      by_contra hne
      have h3 : n=3 := by omega
      omega
    simp [credit,he,hr]; omega
  · by_cases hv : a.v=0
    · have hp := pureLeft posn h hv
      have hb := Nat.le_of_dvd (by omega : 0 < 2*a.r) hp
      have he : m=4 := by
        by_contra hne
        have h3 : m=3 := by omega
        subst m
        have hr2 : a.r=2 := by omega
        rw [hr2] at hp
        norm_num at hp
      simp [credit,he,hv]; omega
    · exact (notOneEach hm hmn h (by omega) (by omega)).elim

private theorem rowBound {m n : ℕ} {a : Cell} (hm : 3 ≤ m) (hmn : m < n)
    (h : Valid m n a) :
    3 * BoundaryCount a + (if BoundaryCount a < Resource a then 6 else 0) ≤
      3 * Resource a + 2*(a.r+a.v) + credit m n a.r a.v := by
  have hb := h.bound
  have hp := h.parity
  split_ifs with hn
  · omega
  · by_cases he : BoundaryCount a ≤ Resource a
    · omega
    · have ht : 0<a.r+a.v := by
        by_contra hz
        exact he (h.tipFree (by omega))
      have hc := justifyCredit hm hmn h.angle ht
      omega

private theorem credit_add (m n r v r' v' : ℕ) :
    credit m n (r+r') (v+v') = credit m n r v + credit m n r' v' := by
  unfold credit
  split_ifs <;> omega

private theorem sumRowBound {m n : ℕ} (hm : 3 ≤ m) (hmn : m < n) (L : List Cell)
    (hval : ∀ a ∈ L, Valid m n a) :
    3 * (total Cell.r L + total Cell.v L + total Cell.w L) +
      total (fun a => if BoundaryCount a < Resource a then 6 else 0) L ≤
    3 * (total Cell.p L + total Cell.q L) + 2*(total Cell.r L + total Cell.v L) +
      credit m n (total Cell.r L) (total Cell.v L) := by
  induction L with
  | nil => simp [credit]
  | cons a l ih =>
    have h := rowBound hm hmn (hval a (by simp))
    have e := ih (fun b hb => hval b (by simp [hb]))
    simp only [total_cons,credit_add]
    unfold BoundaryCount Resource at h e ⊢
    omega

private theorem someNeg {L : List Cell} {a : Cell} (ha : a ∈ L) (hn : Negative a) :
    6 ≤ total (fun b => if BoundaryCount b < Resource b then 6 else 0) L := by
  induction L with
  | nil => simp at ha
  | cons b l ih =>
    simp only [total_cons]
    rcases List.mem_cons.mp ha with he | he
    · subst b
      simp [Negative] at hn
      simp [hn]
    · have := ih he
      omega

/-- A counterexample to nonnegative complement topology has at most 22 total
host tips for k≤3.  No row rank, sign, side-length arithmetic or cyclic-order
assumption appears in this inequality. -/
theorem sideSum_le_22 {m n : ℕ} (hm : 3 ≤ m) (hmn : m < n) (L : List Cell)
    (hval : ∀ a ∈ L, Valid m n a)
    (hr : total Cell.r L=m) (hv : total Cell.v L=n)
    (hp : total Cell.p L≤4) (hq : total Cell.q L≤4)
    (hn : ∃ a ∈ L, Negative a) : m+n≤22 := by
  obtain ⟨a,ha,hna⟩ := hn
  have hh := sumRowBound hm hmn L hval
  have hc := someNeg ha hna
  rw [hr,hv] at hh
  have hcredit : credit m n m n ≤ 4 := by
    unfold credit
    split_ifs <;> omega
  omega

end CurvedJ3.CellLedger
