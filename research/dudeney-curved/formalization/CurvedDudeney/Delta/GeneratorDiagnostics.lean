import CurvedDudeney.Delta.Generator

namespace CurvedDudeney.Delta

/-- Diagnostic only; evaluation is not a proof of geometric coverage or
finite exclusion. Compare with the unreduced R3 reference enumeration. -/
def dedupForDiagnostic (xs : List Model) : List Model :=
  xs.foldl (fun acc m => if m ∈ acc then acc else m :: acc) []

#eval ((profiles true).length, (profiles false).length)
#eval generatedModels.length
#eval (dedupForDiagnostic generatedModels).length

end CurvedDudeney.Delta
