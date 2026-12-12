import CurvedDudeney.Direct.Pairing
import Mathlib.Data.Fintype.EquivFin

/-!
The finite exterior return lemma. This is independent of all interior
residual arcs and does not require a stop time for through-to-through walks.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Straight
variable {X A : Type} {M : Matching X} {S : Straight M A} {F : Finset (Band A)}

namespace Pairing
variable (P : S.Pairing F)

/-- Count one representative per pair. The order is auxiliary. -/
def first (b : ↥F) : Prop := Fintype.equivFin ↥F b < Fintype.equivFin ↥F (P.mate b)

theorem opposite (b : ↥F) : P.first b ↔ ¬ P.first (P.mate b) := by
  unfold first
  rw [P.inverse b, not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left (fun e =>
    P.free b ((Fintype.equivFin ↥F).injective e.symm)))

open Classical in
def representatives := F.attach.filter P.first

theorem count : 2 * P.representatives.card = F.card := by
  classical
  have eq : P.representatives.card = (F.attach.filter fun b => ¬ P.first b).card := by
    apply Finset.card_bijective P.mate P.inverse.bijective
    intro b
    simpa only [representatives, Finset.mem_filter, Finset.mem_attach, true_and] using P.opposite b
  have add := Finset.card_filter_add_card_filter_not (s := F.attach) P.first
  rw [Finset.card_attach, ← eq] at add
  exact (two_mul _).trans add

theorem ends (b : ↥F) :
    let g := b.val
    let h := (P.mate b).val
    let f := (P.legs b).extend
    Continuous f ∧ ((f g.lo = h.lo ∧ f g.hi = h.hi) ∨ (f g.lo = h.hi ∧ f g.hi = h.lo)) :=
  ⟨(P.legs b).continuous, (P.legs b).endpoints (P.equal b)⟩

end Pairing

/-- A finite partition into original exterior intervals and finitely many
through states suffice. The constructed intervals, their free pairing, the
count identity and cut bound are all conclusions. -/
theorem exterior_returns [Finite A] (S : Straight M A) {G : Finset (Band A)}
    (H : Band.Cover (S.points M.exterior) G) (finite : {x | M.through x}.Finite) :
    ∃ (F : Finset (Band A)) (P : S.Pairing F), Band.Cover (S.points M.regular) F ∧
      2 * P.representatives.card = G.card + (M.finite_cuts finite).toFinset.card ∧
      (M.finite_cuts finite).toFinset.card ≤ finite.toFinset.card := by
  obtain ⟨F, cover, card, le⟩ := S.subdivide H finite
  obtain ⟨P⟩ := S.pairing cover
  exact ⟨F, P, cover, P.count.trans card, le⟩

end CurvedDudeney.Direct.Straight
