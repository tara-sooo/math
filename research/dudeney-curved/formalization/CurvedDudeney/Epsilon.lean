import CurvedDudeney.Contracts

namespace CurvedDudeney.Epsilon

def CheckerSound (models : List Model)
    (admissible : (M : Model) → Cover M → Pairing M → Prop)
    (check : Bool) : Prop :=
  check = true → FiniteClaim models admissible

end CurvedDudeney.Epsilon
