import CurvedDudeney.Delta.Generator
import CurvedDudeney.Epsilon

set_option autoImplicit false
namespace CurvedDudeney

/-- The one executable model universe for both coverage and checking in round two.
The unreduced generator is used directly. No canonicalization theorem is assumed. -/
abbrev sharedModels : List Model := Delta.generatedModels

def sharedCheck (table : Model → Epsilon.CertificateTable) : Bool :=
  Epsilon.checkModels (sharedModels.map fun m => (m, table m))

theorem sharedCheckerSound (table : Model → Epsilon.CertificateTable)
    (h : sharedCheck table = true) : FiniteClaim sharedModels Admissible := by
  intro M hM C P ha hp
  have hs := Epsilon.checkerSound (sharedModels.map fun m => (m, table m)) h
  apply hs M _ C P ha hp
  exact List.mem_map.mpr ⟨(M, table M), List.mem_map.mpr ⟨M, hM, rfl⟩, rfl⟩

/-- An independently verified transport from a checked list is also acceptable.
The premise must preserve the complete model predicate, not just the model count. -/
def FiniteClaimTransport (checked actual : List Model) : Prop :=
  FiniteClaim checked Admissible → FiniteClaim actual Admissible

end CurvedDudeney
