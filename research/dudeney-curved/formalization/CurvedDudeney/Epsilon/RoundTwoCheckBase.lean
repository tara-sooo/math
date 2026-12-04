import CurvedDudeney.Epsilon.FastCheck
import CurvedDudeney.Epsilon.RoundTwoProfileData

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

theorem checked_append {α : Type} (f : α → Bool) (xs : List α) (n : ℕ)
    (h₁ : (xs.take n).all f = true) (h₂ : (xs.drop n).all f = true) :
    xs.all f = true := by
  rw [← List.take_append_drop n xs, List.all_append, h₁, h₂] <;> rfl

end CurvedDudeney.Epsilon
