import OMAStatements.S_oeis_a110312

-- Reduction oeis-a110312.R1 of A110312.
-- Credit: @tara-sooo
-- Separate the triangle and square from the remaining sixteen cases.

namespace OMA.R_oeis_a110312_R1

open OMA.S_oeis_a110312

def H1 : Prop := a 3 = 4

def H2 : Prop := a 4 = 1

def H3 : Prop :=
  ∀ i : Fin 18, 2 ≤ i.val → a (i + 3) = conjectured i

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a110312.main := by
  intro h1 h2 h3 i
  by_cases h0 : i.val = 0
  · have hi : i = (0 : Fin 18) := Fin.ext h0
    subst i
    change a 3 = 4
    exact h1
  by_cases h : i.val = 1
  · have hi : i = (1 : Fin 18) := Fin.ext h
    subst i
    change a 4 = 1
    exact h2
  exact h3 i (by omega)

end OMA.R_oeis_a110312_R1
