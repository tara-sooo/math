import CurvedDudeney.Direct.Bands
import CurvedDudeney.Direct.LocalCuts
import CurvedDudeney.Direct.Straight

/-!
The only subdivision is on the exterior. It removes precisely the starts
that first reach a through state. Two different starts cannot count the
same cut, even if both sides of that cut occur in the return diagram.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Straight
open Set
variable {X A : Type} {M : Matching X} (S : Straight M A)

def points (p : X → Prop) (a : A) (z : ℝ) :=
  ∃ x, S.carrier x = a ∧ S.pos x = z ∧ p x

theorem point_iff {p : X → Prop} {x : X} :
    S.points p (S.carrier x) (S.pos x) ↔ p x := by
  constructor
  · rintro ⟨y, ha, hz, h⟩
    exact (S.unique y x ha hz) ▸ h
  · exact fun h => ⟨x, rfl, rfl, h⟩

theorem cut_many {p : X → Prop} {G : Finset (Band A)} (H : Band.Cover (S.points p) G)
    (D : Finset X) (hD : ∀ x ∈ D, p x) :
    ∃ F : Finset (Band A), Band.Cover (S.points (fun x => p x ∧ x ∉ D)) F ∧
      F.card = G.card + D.card := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨G, by simpa using H, by simp⟩
  | @insert x D fresh ih =>
    obtain ⟨F, cov, card⟩ := ih (fun y hy => hD _ (Finset.mem_insert_of_mem hy))
    obtain ⟨F', cov', card'⟩ := cov.cut (S.carrier x) (S.pos x)
      (S.point_iff.mpr ⟨hD x (Finset.mem_insert_self _ _), fresh⟩)
    refine ⟨F', ?_, by rw [card', card, Finset.card_insert_of_notMem fresh, Nat.add_assoc]⟩
    have eq : S.points (fun y => p y ∧ y ∉ insert x D) =
        fun a t => S.points (fun y => p y ∧ y ∉ D) a t ∧
          (a, t) ≠ (S.carrier x, S.pos x) := by
      funext a t
      apply propext
      constructor
      · rintro ⟨y, rfl, rfl, hy, hn⟩
        refine ⟨⟨y, rfl, rfl, hy, fun e => hn (Finset.mem_insert_of_mem e)⟩, fun e => ?_⟩
        have ey := Prod.mk.inj e
        exact hn (Finset.mem_insert.mpr (.inl (S.unique y x ey.1 ey.2)))
      · rintro ⟨⟨y, rfl, rfl, hy, hn⟩, ne⟩
        exact ⟨y, rfl, rfl, hy, fun e => (Finset.mem_insert.mp e).elim
          (fun he => ne (by rw [he])) hn⟩
    rwa [eq]

/-- Each singular exterior start creates one extra interval. The number of
new intervals is at most the number of through states. -/
theorem subdivide {G : Finset (Band A)} (H : Band.Cover (S.points M.exterior) G)
    (finite : {x | M.through x}.Finite) :
    ∃ F : Finset (Band A), Band.Cover (S.points M.regular) F ∧
      F.card = G.card + (M.finite_cuts finite).toFinset.card ∧
      (M.finite_cuts finite).toFinset.card ≤ finite.toFinset.card := by
  have fin := M.finite_cuts finite
  obtain ⟨F, cov, card⟩ := S.cut_many H fin.toFinset
    (fun _ hx => (fin.mem_toFinset.mp hx).1)
  have eq : (fun x => M.exterior x ∧ x ∉ fin.toFinset) = M.regular := by
    funext x
    simp only [Set.Finite.mem_toFinset, Matching.cuts, mem_setOf_eq, Matching.regular]
    exact propext ⟨fun h => ⟨h.1, fun e => h.2 ⟨h.1, e⟩⟩, fun h => ⟨h.1, fun e => h.2 e.2⟩⟩
  rw [eq] at cov
  refine ⟨F, cov, card, Finset.card_le_card_of_injOn M.hit ?_ ?_⟩
  · exact fun _ hx => finite.mem_toFinset.mpr (M.hit_spec (fin.mem_toFinset.mp hx)).2
  · exact fun _ hx _ hy => M.hit_inj (fin.mem_toFinset.mp hx) (fin.mem_toFinset.mp hy)

end CurvedDudeney.Direct.Straight
