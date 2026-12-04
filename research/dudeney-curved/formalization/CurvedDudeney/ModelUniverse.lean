import CurvedDudeney.Delta.Generator

set_option autoImplicit false
namespace CurvedDudeney

/-- Single executable model universe; no unproved symmetry quotient. -/
abbrev sharedModels : List Model := Delta.generatedModels

end CurvedDudeney
