import CurvedDudeney.Direct.Reversal
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card

/-!
A cut is an exterior state whose first stop is a through state. Two such
starts cannot use the same through state. Site labels used in a component
must distinguish the two placements.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Matching
open ExteriorGap Set
variable {X V : Type} (M : Matching X)

def cuts : Set X := {x | M.exterior x ∧ M.singular x}

open Classical in
def hit (x : X) : X :=
  if h : M.singular x then run M.step h.choose x else x

theorem hit_spec {x : X} (hx : x ∈ M.cuts) :
    M.Returns x (M.hit x) ∧ M.through (M.hit x) := by
  have h : M.singular x := hx.2
  rw [hit, dif_pos h]
  exact ⟨⟨_, h.choose_spec.1, rfl⟩, h.choose_spec.2⟩

theorem hit_inj : InjOn M.hit M.cuts := by
  intro x hx y hy e
  obtain ⟨m, a, ha⟩ := (M.hit_spec hx).1
  obtain ⟨n, b, hb⟩ := (M.hit_spec hy).1
  exact (firstInjective (terminal := M.terminal) M.injective (M.stop x hx.1) (M.stop y hy.1) a b
    (ha.trans (e.trans hb.symm))).2

theorem finite_cuts (h : {x | M.through x}.Finite) : M.cuts.Finite :=
  h.of_injOn (fun _ hx => (M.hit_spec hx).2) M.hit_inj

/-- Local version. The only geometric obligations are that the stop belongs
to the same component and that a site has at most one through state. -/
theorem cuts_le_branches (starts : Finset X) (sites : Finset V) (site : X → V)
    (sub : ↑starts ⊆ M.cuts)
    (localHit : ∀ x ∈ starts, site (M.hit x) ∈ sites)
    (unique : ∀ x y, M.through x → M.through y → site x = site y → x = y) :
    starts.card ≤ sites.card := by
  apply Finset.card_le_card_of_injOn (site ∘ M.hit) (fun x hx => localHit x hx)
  intro x hx y hy eq
  exact M.hit_inj (sub hx) (sub hy)
    (unique _ _ (M.hit_spec (sub hx)).2 (M.hit_spec (sub hy)).2 eq)

end CurvedDudeney.Direct.Matching
