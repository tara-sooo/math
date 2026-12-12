import CurvedDudeney.Direct.Lines
import CurvedDudeney.Direct.DiskCount

/-!
Counting exterior intervals. The finite collection of straight lines
provides the starting bands. The first-return argument supplies the
pairing identity used in the disk count.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Lines
open Set
variable {A : Type} (L : Lines A)

/-- Non-exterior points where there is no ordinary partner. -/
def stops : Set L.Point := {x | (¬ ∃ y, overlap x y) ∧ x.label ∉ L.outer}

def whole (a : Label A) : Band (Label A) := ⟨a, 0, L.length a.2⟩

def bands (s : Finset (Label A)) := s.map (⟨L.whole, fun _ _ e => congrArg Band.label e⟩ :
  Label A ↪ Band (Label A))

theorem bands_card (s : Finset (Label A)) : (L.bands s).card = s.card := Finset.card_map _

namespace Compatible
variable {L} (H : L.Compatible) [Finite A]

theorem starting : Band.Cover (H.straight.points H.matching.exterior) (L.bands L.outer) := by
  constructor
  · intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hg
    change Band.Gap _ (L.whole a)
    refine ⟨L.positive a.2, fun t l r => ⟨⟨a, t, l, r⟩, rfl, rfl, ha⟩, ?_, ?_⟩
    · rintro ⟨x, _, e, _⟩
      exact x.interior.1.ne' e
    · rintro ⟨x, b, e, _⟩
      change x.label = a at b
      change x.pos = L.length a.2 at e
      rw [← b] at e
      exact x.interior.2.ne e
  · rintro a z ⟨x, rfl, rfl, hx⟩
    exact ⟨L.whole x.label, Finset.mem_map.mpr ⟨_, hx, rfl⟩, rfl, x.interior⟩

omit [Finite A] in
theorem finite_through (finite : L.stops.Finite) : {x | H.matching.through x}.Finite := by
  have eq : {x | H.matching.through x} = L.stops := by
    ext x
    exact and_congr (switch_fixed x) Iff.rfl
  rwa [eq]

/-- Finite exterior returns for the two-placement straight-segment model.
No return assumption is made about any point. -/
theorem finite_returns (finite : L.stops.Finite) :
    ∃ (F : Finset (Band (Label A))) (P : H.straight.Pairing F),
      Band.Cover (H.straight.points H.matching.regular) F ∧
      2 * P.representatives.card = L.outer.card +
        (H.matching.finite_cuts (H.finite_through finite)).toFinset.card ∧
      (H.matching.finite_cuts (H.finite_through finite)).toFinset.card ≤ finite.toFinset.card := by
  obtain ⟨F, P, cover, count, le⟩ := H.straight.exterior_returns H.starting (H.finite_through finite)
  rw [L.bands_card] at count
  refine ⟨F, P, cover, count, le.trans (Finset.card_le_card ?_)⟩
  intro x hx
  obtain ⟨fix, outside⟩ := (H.finite_through finite).mem_toFinset.mp hx
  exact finite.mem_toFinset.mpr ⟨(switch_fixed x).mp fix, outside⟩

end Compatible
end CurvedDudeney.Direct.Lines
