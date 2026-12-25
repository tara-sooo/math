import audit.FlatIncidence
import audit.FlatMass
namespace CurvedJ3.AuditGap
variable {G : Type*} [AddCommMonoid G] [PartialOrder G] [IsOrderedAddMonoid G]
/-- Two distinct true mates of the two intervals filling one source row
must both lie on the target row of its unique endpoint color. A larger
source side is impossible even when the rest of the target row is nonempty. -/
theorem no_full_side_to_one_flat {ι κ ρ : Type*} (next : ι ≃ ι)
    (col : ι→κ) (row : ι→ρ) (tipColor : κ) (t : ι)
    (only : ∀ j, col j=tipColor → j=t) (flat : row (next.symm t)=row t)
    (segments : ρ→List ι) (onrow : ∀ i, i∈segments (row i))
    (len : ι→G) (nonneg : ∀ i,0≤len i) {A M : G}
    (tot : ∀ r, ((segments r).map len).sum=M) (lt : M<A)
    {i j : ι} (ne : i≠j) (hi : col i=tipColor ∨ col (next i)=tipColor)
    (hj : col j=tipColor ∨ col (next j)=tipColor) (full : len i+len j=A) : False := by
  have eq := incident_to_unique_flat next next.symm next.symm_apply_apply col row tipColor t only flat hi hj
  have hj' : j∈segments (row i) := by rw [eq]; exact onrow j
  have h := pair_le_mass len (segments (row i)) (fun k _ => nonneg k) (onrow i) hj' ne
  rw [full,tot] at h
  exact not_le_of_gt lt h


#print axioms no_full_side_to_one_flat
end CurvedJ3.AuditGap
