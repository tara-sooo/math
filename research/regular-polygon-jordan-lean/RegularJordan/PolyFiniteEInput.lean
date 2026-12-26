import RegularJordan.PolyTrueResidual
import JordanDissection.PolygonalVolume

/-! Turn the actual redrawing into exactly the three-piece input of the
upstream preconnected theorem. Span, equality of the two full covers,
and disjointness on both sides come from the redrawing, not from new
assumptions. The abstraction below unfolds to Filling.SegmentCover
when the terminal module is linked. -/
noncomputable section
open Set CurvedDudeney RegularPolygonJordan.Physical
namespace CurvedJ3.PolyReplace
open JordanDissection.PolygonalCoordinates
open PolygonDissection.ProblemStatement

def TerminalPiece (A : Set (ℝ×ℝ)) : Prop :=
  (∃ n : ℕ, ∃ a b : Fin n→(ℝ×ℝ), frontier A ⊆ ⋃ k,segment ℝ (a k) (b k)) ∧
  IsPreconnected (interior A)

theorem finite_residual_implies_E_input {H : Bool→Set CurvedDudeney.Plane}
    {P : Bool→Fin 3→Set CurvedDudeney.Plane}
    (h : ∀ t, Partition (H t) (P t)) (hconv : ∀ t, Convex ℝ (H t))
    (T : ∀ t, TwoCuts (H t) (P t)) (K : ∀ t, Retainers (P t)) (Z : Bool→Set CurvedDudeney.Plane)
    (hz : ∀ t, (Z t).Finite) (hrim : ∀ t, frontier (H t)⊆(K t).kept)
    (hsites : ∀ t, (sites (T t) : Set CurvedDudeney.Plane)⊆(K t).kept ∪ Z t)
    (g : Fin 3→CurvedDudeney.Plane ≃ᵢ CurvedDudeney.Plane) (hP : ∀ i, g i '' P false i=P true i)
    (hpunct : ∀ i, g i '' (frontier (P false i) \ ((K false).kept ∪ Z false)) =
      frontier (P true i) \ ((K true).kept ∪ Z true)) :
    AtMostThree TerminalPiece (coords '' H false) (coords '' H true) := by
  obtain ⟨Q,hq,src,dst,ds,dt⟩ := polygonalize_actual_finite_residual h hconv T K Z hz hrim hsites g hP hpunct
  exact ⟨3,by decide,commonDissection TerminalPiece Q g
    (fun i => weak_piece_transfer (hq i).1 (hq i).2) src dst ds dt⟩

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.finite_residual_implies_E_input
