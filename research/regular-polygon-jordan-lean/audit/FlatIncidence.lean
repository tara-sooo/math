import Init
/-! Incidence at a unique marked target flat, independent of the size of the
crowded side. No imported library about polygons or even permutations. -/
namespace CurvedJ3.AuditGap
universe u v w
theorem incident_to_unique_flat {ι : Type u} {κ : Type v} {ρ : Type w}
    (next prev : ι → ι) (back : ∀ i, prev (next i) = i)
    (col : ι→κ) (row : ι→ρ) (tipColor : κ) (t : ι)
    (only : ∀ j, col j=tipColor → j=t) (flat : row (prev t)=row t)
    {i j : ι} (hi : col i=tipColor ∨ col (next i)=tipColor)
    (hj : col j=tipColor ∨ col (next j)=tipColor) : row i=row j := by
  have same {z : ι} (hz : col z=tipColor ∨ col (next z)=tipColor) : row z=row t := by
    cases hz with
    | inl h => exact congrArg row (only _ h)
    | inr h =>
      have he : z=prev t := (back z).symm.trans (congrArg prev (only _ h))
      exact (congrArg row he).trans flat
  exact (same hi).trans (same hj).symm

#print axioms incident_to_unique_flat
end CurvedJ3.AuditGap
