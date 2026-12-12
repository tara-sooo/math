import Init

/-! Arithmetic part of the lower bound on |D|, independent of the geometry.
    With n = |D|, clear the denominators in n^4 - 768 = (16x)^2 + (16y)^2.
    Only the displayed natural-number equation is used. -/
set_option autoImplicit false
namespace CurvedDudeney.Direct.SmallNorm

private def Test (p b : Nat) : Prop :=
  (∀ x y : Fin p, (x.val*x.val + y.val*y.val) % p = 0 → x.val = 0 ∧ y.val = 0) ∧
  (∀ q : Fin p, b * (q.val*q.val) % p = 0 → q.val = 0)

private theorem noRep (p b : Nat) (hp : 1 < p) (test : Test p b)
    (x y q : Nat) (hq : 0 < q)
    (h : x*x + y*y = p * (b * (q*q))) : False := by
  have pos : 0 < p := by omega
  induction q using Nat.strongRecOn generalizing x y with
  | ind q ih =>
    have xy : x%p=0 ∧ y%p=0 := by
      apply test.1 ⟨x%p,Nat.mod_lt _ pos⟩ ⟨y%p,Nat.mod_lt _ pos⟩
      change ((x%p)*(x%p) + (y%p)*(y%p))%p = 0
      rw [Nat.add_mod, ← Nat.mul_mod, ← Nat.mul_mod, ← Nat.add_mod, h]
      exact Nat.mod_eq_zero_of_dvd ⟨_,rfl⟩
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero xy.1
    obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero xy.2
    have h1 : b * (q*q) = p * (u*u + v*v) := by
      apply Nat.mul_left_cancel pos
      rw [← h, hu,hv, Nat.mul_add, Nat.mul_add]
      congr 1 <;> ac_rfl
    have dq : q%p=0 := by
      apply test.2 ⟨q%p,Nat.mod_lt _ pos⟩
      change b * ((q%p)*(q%p)) % p = 0
      rw [Nat.mul_mod b, ← Nat.mul_mod q q, ← Nat.mul_mod, h1]
      exact Nat.mod_eq_zero_of_dvd ⟨_,rfl⟩
    obtain ⟨r,hr⟩ := Nat.dvd_of_mod_eq_zero dq
    have rpos : 0 < r := by
      rw [hr] at hq
      exact Nat.pos_of_mul_pos_left hq
    have lt : r < q := by
      rw [hr]
      simpa using Nat.mul_lt_mul_of_pos_right hp rpos
    apply ih r lt u v rpos
    apply Nat.mul_left_cancel pos
    rw [← h1, hr]
    ac_rfl

private theorem test3 : Test 3 176 := by
  unfold Test
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem test23 : Test 23 71 := by
  unfold Test
  decide

theorem lowerBound (n x y q : Nat) (hq : 0 < q)
    (h : n^4 * (q*q) = 768 * (q*q) + (x*x + y*y)) : 8 ≤ n := by
  by_cases small : n ≤ 5
  · have l := Nat.mul_le_mul_right (q*q) (Nat.pow_le_pow_left small 4)
    have t := Nat.mul_pos hq hq
    change n^4 * (q*q) ≤ 625 * (q*q) at l
    omega
  by_cases six : n=6
  · subst n
    change 1296 * (q*q) = _ at h
    exact False.elim (noRep 3 176 (by decide) test3 x y q hq (by omega))
  by_cases seven : n=7
  · subst n
    change 2401 * (q*q) = _ at h
    exact False.elim (noRep 23 71 (by decide) test23 x y q hq (by omega))
  omega

end CurvedDudeney.Direct.SmallNorm
