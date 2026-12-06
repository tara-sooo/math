import CurvedDudeney.ArcGeometry
import CurvedDudeney.StraightClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.EnumerationFree
open scoped BigOperators Classical

/-- Edges are independent IDs, so parallel edges are not collapsed. -/
structure BipartiteCorners (E L R : Type) where
  left : E → L
  right : E → R

section Balance
variable {E L R : Type} [Fintype E] [Fintype L] [Fintype R]

def vertexWeight {V : Type} (atVertex : E → V) (w : E → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ e : E, if atVertex e = v then w e else 0

/-- Push a finite edge weight to vertices. This also proves the
degree sum on taking unit weights; no simplicity assumption. -/
theorem sum_vertexWeight {V : Type} [Fintype V]
    (atVertex : E → V) (w : E → ℝ) (S : Finset V) :
    ∑ v ∈ S, vertexWeight atVertex w v =
      ∑ e : E, if atVertex e ∈ S then w e else 0 := by
  classical
  unfold vertexWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : atVertex e ∈ S
  · rw [if_pos he, Finset.sum_eq_single (atVertex e)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact (h he).elim
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro b hb
    have hn : atVertex e ≠ b := fun h => he (h.symm ▸ hb)
    simp [hn]

theorem component_balance (G : BipartiteCorners E L R) (w : E → ℝ)
    (S : Finset L) (T : Finset R)
    (h : ∀ e, G.left e ∈ S ↔ G.right e ∈ T) :
    ∑ v ∈ S, vertexWeight G.left w v =
      ∑ v ∈ T, vertexWeight G.right w v := by
  classical
  rw [sum_vertexWeight, sum_vertexWeight]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : G.left e ∈ S
  · simp [he,(h e).mp he]
  · have hn : G.right e ∉ T := fun hr => he ((h e).mpr hr)
    simp [he,hn]

/-- A finite block degree sum, expressed in real weights so it is
also usable for shifted angles. -/
theorem component_degree_sum (G : BipartiteCorners E L R)
    (S : Finset L) (T : Finset R) (U : Finset E)
    (hl : ∀ e, G.left e ∈ S ↔ e ∈ U)
    (hr : ∀ e, G.right e ∈ T ↔ e ∈ U) :
    (∑ v ∈ S, vertexWeight G.left (fun _ => 1) v) +
      (∑ v ∈ T, vertexWeight G.right (fun _ => 1) v) = 2 * (U.card : ℝ) := by
  classical
  rw [sum_vertexWeight, sum_vertexWeight]
  have h₁ : (∑ e : E, if G.left e ∈ S then (1 : ℝ) else 0) = (U.card : ℝ) := by
    simp only [hl]
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun e => e ∈ U) = U := by ext; simp
    rw [he]
    simp
  have h₂ : (∑ e : E, if G.right e ∈ T then (1 : ℝ) else 0) = (U.card : ℝ) := by
    simp only [hr]
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun e => e ∈ U) = U := by ext; simp
    rw [he]
    simp
  rw [h₁,h₂]
  ring

end Balance

/-- Signed cyclomatic rank avoids truncating a disconnected or empty graph.
The connectivity proof establishes nonnegativity for actual components. -/
def rankInt (edges vertices : ℕ) : ℤ := (edges : ℤ) - vertices + 1

theorem leaf_excess_identity (edges vertices leaves excess : ℕ)
    (h : (2 : ℤ) * edges = 2 * (vertices : ℤ) - leaves + excess) :
    (leaves : ℤ) = 2 - 2 * rankInt edges vertices + excess := by
  unfold rankInt
  omega

/-- General polygon charge. tTheta/sTheta sum the actual tip wedge
angles in units of pi, including split tips. b is total positive
degree excess; K counts added exterior cuts; sigma counts split tips. -/
theorem universal_angle_charge
    (FT FS KT KS bT bS sigmaT sigmaS t s tTheta sTheta beta : ℝ)
    (hLeaf : bT+bS = t+s-sigmaT-sigmaS+KT+KS-2+2*beta)
    (hCharge : t-tTheta+FT-KT+sigmaT+bT =
      s-sTheta+FS-KS+sigmaS+bS) :
    FT-FS+2*(bT-KT+sigmaT) = tTheta+2*s-sTheta-2+2*beta := by
  linarith only [hLeaf,hCharge]

theorem dudeney_angle_charge
    (FT FS KT KS bT bS sigma t s beta : ℝ)
    (hLeaf : bT+bS = t+s-sigma+KT+KS-2+2*beta)
    (hCharge : 2*t/3+FT-KT+bT = s/2+FS-KS+sigma+bS) :
    FT-FS+2*(bT-KT) = t/3+3*s/2-2+2*beta := by
  linarith only [hLeaf,hCharge]

theorem tip_congruence (t s u v : ℤ)
    (h : 4*t+6*u = 3*s+6*v) : t % 3 = 0 ∧ s % 2 = 0 := by
  omega

theorem six_or_seven (m LT LS D s k : ℕ)
    (ht : 6 ≤ LT) (hs : 5 ≤ LS) (hcount : 2*m = LT+LS)
    (hbudget : LT+LS+D+s = 15+k) (hk : k ≤ D) :
    m = 6 ∨ m = 7 := by omega

theorem strip_count_preserving (m c A B : ℕ)
    (_hm : 4 ≤ m) (hr : c+4 = m+2*A+B)
    (hc : c ≤ m) (hp : c%2 = m%2) :
    c+4=m ∨ c+2=m ∨ c=m := by omega

theorem unique_annulus (m c A B : ℕ)
    (hr : c+4=m+2*A+B) (hc : c+2=m) (ha : 0<A) :
    A=1 ∧ B=0 := by omega

theorem seven_pair_inventory (D s k : ℕ)
    (h : 14+D+s=15+k) (hk : k≤D) : s≤1 := by omega

/-- A finite fixed-point-free involution gives even cardinality, via
a canonical representative for each two-element orbit. -/
theorem paired_card_even {X : Type} [Fintype X]
    (p : X → X) (hp : Function.Involutive p) (hf : ∀ x, p x ≠ x) :
    ∃ n : ℕ, Fintype.card X = 2*n := by
  classical
  let key := Fintype.equivFin X
  let S := {x : X // (key x).val < (key (p x)).val}
  let e : X ≃ S × Bool :=
    { toFun := fun x => if h : (key x).val < (key (p x)).val then (⟨x,h⟩,false)
        else (⟨p x,by
          rw [hp x]
          have hn : (key x).val ≠ (key (p x)).val := by
            intro he
            exact hf x (key.injective (Fin.ext he).symm)
          omega⟩,true)
      invFun := fun y => if y.2 then p y.1.val else y.1.val
      left_inv := by
        intro x
        by_cases h : (key x).val < (key (p x)).val
        · simp [h]
        · simp [h,hp x]
      right_inv := by
        rintro ⟨⟨x,hx⟩,b⟩
        cases b
        · simp [hx]
        · have hn : ¬ (key (p x)).val < (key (p (p x))).val := by
            rw [hp x]
            omega
          simp [hn]
          exact Subtype.ext (hp x) }
  refine ⟨Fintype.card S,?_⟩
  calc
    Fintype.card X = Fintype.card (S × Bool) := Fintype.card_congr e
    _ = 2*Fintype.card S := by simp [Nat.mul_comm]

end CurvedDudeney.EnumerationFree
