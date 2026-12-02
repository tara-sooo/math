import RandomPascal.Certificate

/-!
# Soundness of the integer inequalities at a checked ray

This module relates the existing exact-integer checker to the real local
gap, including the denominator and the four polarized coefficients.
No claim about the completeness or acceptance of ray enumeration is used.
-/

noncomputable section
namespace RandomPascal

theorem iabs_cast (z : Int) : (iabs z : ℝ) = |(z : ℝ)| := by
  cases z with
  | ofNat n => simp [iabs, Int.natAbs]
  | negSucc n =>
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hneg : (Int.negSucc n : ℝ) ≤ 0 := by
      simp only [Int.cast_negSucc]
      linarith
    rw [abs_of_nonpos hneg]
    change (↑(Int.ofNat (n+1)) : ℝ) = -(Int.negSucc n : ℝ)
    simp [Int.cast_negSucc, Nat.cast_succ] <;> ring

private theorem foldl_cast_scaled {α : Type*} (xs : List α)
    (g : α → Int) (h : α → ℝ) (s : Int) (q : ℝ)
    (hg : ∀ t, (g t : ℝ) = q * h t) :
    (↑(xs.foldl (fun acc t => acc + g t) s) : ℝ) =
      (s : ℝ) + q * xs.foldr (fun t acc => h t + acc) 0 := by
  induction xs generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, List.foldr_cons, ih, Int.cast_add, hg]
    ring

theorem dot_cast (v x : V3) :
    (dot v x : ℝ) = realDot v x.a x.b x.c := by
  simp [dot, realDot]

theorem f6_cast (cert : Certificate) (x : V3) :
    (f6 cert x : ℝ) = 600000 * potential cert x.a x.b x.c := by
  unfold f6 potential
  rw [← Array.foldl_toList]
  rw [foldl_cast_scaled _ _ (fun t =>
    (t.f : ℝ) * (|realDot t.v x.a x.b x.c| + |realDot t.w x.a x.b x.c|) /
      (2*100000)) _ 600000]
  · push_cast
    norm_num [D]
    <;> ring
  · intro t
    push_cast
    rw [iabs_cast, iabs_cast, dot_cast, dot_cast]
    ring

theorem h6_cast (cert : Certificate) (x : V3) :
    (h6 cert x : ℝ) = 600000 * correction cert x.a x.b x.c := by
  unfold h6 correction
  rw [← Array.foldl_toList]
  rw [foldl_cast_scaled _ _ (fun t =>
    (t.h : ℝ) * (|realDot t.v x.a x.b x.c| - |realDot t.w x.a x.b x.c|) /
      100000) _ 600000]
  · push_cast
    ring
  · intro t
    push_cast
    rw [iabs_cast, iabs_cast, dot_cast, dot_cast]
    ring

def lowP (cert : Certificate) : ℝ := (cert.lo : ℝ) / cert.den
def highP (cert : Certificate) : ℝ := (cert.hi : ℝ) / cert.den

/-- Sum, not average, of the gaps with exactly k high endpoint probabilities. -/
def polarizedSum (cert : Certificate) (k : Nat) (a b c d : ℝ) : ℝ :=
  let L := lowP cert
  let U := highP cert
  let G := fun p q r => gap (potential cert) (correction cert) p q r a b c d
  match k with
  | 0 => G L L L
  | 1 => G U L L + G L U L + G L L U
  | 2 => G L U U + G U L U + G U U L
  | 3 => G U U U
  | _ => 0

/- The four cases are finite (eight independent outcomes and eight masks).
All arithmetic below is symbolic in the coefficients and input coordinates. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem rayCoefficient_cast (cert : Certificate) (x : V4) (k : Fin 4)
    (hd : cert.den ≠ 0) :
    (rayCoefficient cert x k : ℝ) =
      1200000 * (cert.den : ℝ)^3 *
        polarizedSum cert k x.a x.b x.c x.d := by
  have hd' : (cert.den : ℝ) ≠ 0 := by exact_mod_cast hd
  fin_cases k <;>
    norm_num [rayCoefficient, weights, weight, probabilityFactor, bit, pop3, bin3,
      List.range_succ, List.foldl, polarizedSum, lowP, highP, gap, expect3, mix] <;>
    push_cast <;>
    simp only [f6_cast, h6_cast, left3, right3, output, child, bit] <;>
    norm_num [iabs_cast] <;>
    push_cast <;>
    (try simp only [iabs_cast]) <;>
    field_simp [hd'] <;>
    ring

theorem checkRay_coefficient (cert : Certificate) (x : V4)
    (hd : 0 < cert.den) (hcheck : checkRay cert x = true) (k : Fin 4) :
    (bin3 k : ℝ) * ((x.a : ℝ)+x.b+x.c+x.d) / 100000 ≤
      polarizedSum cert k x.a x.b x.c x.d := by
  have hk : k.val ∈ List.range 4 := List.mem_range.mpr k.isLt
  have hh := List.all_eq_true.mp hcheck k.val hk
  have hi : 12*D*bin3 k.val*cert.den^3*(x.a+x.b+x.c+x.d) ≤
      rayCoefficient cert x k.val * 100000 := of_decide_eq_true hh
  have hr : (↑(12*D*bin3 k.val*cert.den^3*(x.a+x.b+x.c+x.d) : Int) : ℝ) ≤
      (↑(rayCoefficient cert x k.val * 100000 : Int) : ℝ) := by exact_mod_cast hi
  push_cast at hr
  rw [rayCoefficient_cast cert x k (ne_of_gt hd)] at hr
  norm_num [D] at hr
  have hp : 0 < (cert.den : ℝ) := by exact_mod_cast hd
  have hpos : 0 < (1200000 : ℝ) * (cert.den : ℝ)^3 * 100000 := by positivity
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = 1200000 * (bin3 k.val : ℝ) * (cert.den : ℝ)^3 *
        ((x.a : ℝ)+x.b+x.c+x.d) := by ring
    _ ≤ 1200000 * (cert.den : ℝ)^3 *
        polarizedSum cert k x.a x.b x.c x.d * 100000 := hr
    _ = _ := by ring

/-- A checked integer ray satisfies the real local inequality at every p
in the certificate interval. No geometric completeness assumption. -/
theorem checkRay_sound (cert : Certificate) (x : V4) (p : ℝ)
    (hd : 0 < cert.den) (hinterval : lowP cert < highP cert)
    (hlo : lowP cert ≤ p) (hhi : p ≤ highP cert)
    (hcheck : checkRay cert x = true) :
    ((x.a : ℝ)+x.b+x.c+x.d)/100000 ≤
      gap (potential cert) (correction cert) p p p x.a x.b x.c x.d := by
  let L := lowP cert
  let U := highP cert
  let t := (p-L)/(U-L)
  have hUL : 0 < U-L := sub_pos.mpr hinterval
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hUL.le
  have ht1 : t ≤ 1 := (div_le_one hUL).2 (by linarith)
  have he : L+(U-L)*t = p := by
    dsimp [t]
    field_simp [ne_of_gt hUL]
    <;> ring
  have h0 := checkRay_coefficient cert x hd hcheck (0 : Fin 4)
  have h1 := checkRay_coefficient cert x hd hcheck (1 : Fin 4)
  have h2 := checkRay_coefficient cert x hd hcheck (2 : Fin 4)
  have h3 := checkRay_coefficient cert x hd hcheck (3 : Fin 4)
  norm_num [bin3, polarizedSum] at h0 h1 h2 h3
  rw [← he]
  apply gap_ge_of_polarized _ _ L U t _ _ _ _ _ ht0 ht1
  · linarith
  · linarith
  · linarith
  · linarith

/-- Successful checking of the entire array implies the local bound on
each member; this does not assert that the array contains every extreme ray. -/
theorem checkAll_sound (cert : Certificate) (rs : Array V4) (x : V4)
    (p : ℝ) (hd : 0 < cert.den) (hinterval : lowP cert < highP cert)
    (hlo : lowP cert ≤ p) (hhi : p ≤ highP cert)
    (hcheck : checkAll cert rs = true) (hx : x ∈ rs) :
    ((x.a : ℝ)+x.b+x.c+x.d)/100000 ≤
      gap (potential cert) (correction cert) p p p x.a x.b x.c x.d := by
  apply checkRay_sound cert x p hd hinterval hlo hhi
  exact Array.all_eq_true_iff_forall_mem.mp hcheck x hx

end RandomPascal
