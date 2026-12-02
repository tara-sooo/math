import RandomPascal.FastCheckerCore

namespace RandomPascal

theorem rayCoefficient_formula (c : Certificate) (x : V4) (k : Nat) :
    rayCoefficient c x k =
      bin3 k*c.den^3*rayBase c x+dot8 (weightVector c k) (rayValues c x) := by
  simp [rayCoefficient, rayBase, rayValues, weightVector, oct, dot8,
    List.range_succ, List.foldl]
  <;> ring

theorem checkPrepared_eq (c : Certificate) (x : V4) :
    checkPrepared c (prepare c) x = checkRay c x := by
  unfold checkPrepared prepare checkRay
  rw [List.all_map]
  have hscale (k : Nat) :
      12*D*(bin3 k*c.den^3)*(x.a+x.b+x.c+x.d) =
      12*D*bin3 k*c.den^3*(x.a+x.b+x.c+x.d) := by ring
  simp only [Function.comp_apply, hscale, rayCoefficient_formula]

theorem checkAllFast_eq (c : Certificate) (rs : Array V4) :
    checkAllFast c rs = checkAll c rs := by
  unfold checkAllFast checkAll
  have e : checkPrepared c (prepare c) = checkRay c :=
    funext (checkPrepared_eq c)
  rw [e]

end RandomPascal
