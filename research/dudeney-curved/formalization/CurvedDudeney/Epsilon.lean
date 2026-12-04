import CurvedDudeney.Contracts
import CurvedDudeney.RawFinite

namespace CurvedDudeney.Epsilon

def CheckerSound (models : List Model) (check : Bool) : Prop :=
  check = true → FiniteClaim models Admissible

end CurvedDudeney.Epsilon
