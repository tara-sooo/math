import CurvedDudeney.Contracts

namespace CurvedDudeney.Gamma

/-- Must strengthen the input graph with the actual recurrent support and
endpoint circuit correspondence before proving circularity/terminal exclusion. -/
def Deliverable (actualRankReduction : Prop) : Prop :=
  actualRankReduction → InfiniteCase

end CurvedDudeney.Gamma
