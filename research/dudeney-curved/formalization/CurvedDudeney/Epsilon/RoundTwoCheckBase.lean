import CurvedDudeney.Epsilon.FastCheck
import CurvedDudeney.Epsilon.RoundTwoProfileLiterals

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

theorem checked_append {α : Type} (f : α → Bool) (xs : List α) (n : ℕ)
    (h₁ : (xs.take n).all f = true) (h₂ : (xs.drop n).all f = true) :
    xs.all f = true := by
  calc
    xs.all f = (xs.take n ++ xs.drop n).all f := congrArg (fun ys => ys.all f) (List.take_append_drop n xs).symm
    _ = true := by simp only [List.all_append,h₁,h₂,Bool.true_and]

end CurvedDudeney.Epsilon
