import CurvedDudeney.Direct.ReturnCount

/-!
Relate the actual cardinalities on each side of the exterior pairing to
the complementary components. This separates the remaining Euler and
angle inputs from the first-return proof.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct
variable {A X : Type} {G F : Finset (Band A)}

theorem Band.Cover.unique {p : A → ℝ → Prop} (h : Band.Cover p G) (k : Band.Cover p F) :
    G = F := by
  have sub {U V : Finset (Band A)} (u : Band.Cover p U) (v : Band.Cover p V) : U ⊆ V := by
    intro b hb
    have gap := u.gaps _ hb
    obtain ⟨c, hc, hit⟩ := v.covers b.label b.mid
      (gap.filled _ gap.center.2.1 gap.center.2.2)
    exact ((v.gaps _ hc).unique gap hit gap.center) ▸ hc
  exact Finset.Subset.antisymm (sub h k) (sub k h)

namespace Straight
variable {M : Matching X} (S : Straight M A)

theorem restrict {p : X → Prop} (cover : Band.Cover (S.points p) G)
    (side : A → Prop) [DecidablePred side] :
    Band.Cover (S.points (fun x => p x ∧ side (S.carrier x)))
      (G.filter fun g => side g.label) := by
  constructor
  · intro b hb
    obtain ⟨mem, color⟩ := Finset.mem_filter.mp hb
    have gap := cover.gaps b mem
    refine ⟨gap.positive, ?_, ?_, ?_⟩
    · intro z l r
      obtain ⟨x, a, t, hx⟩ := gap.filled z l r
      exact ⟨x, a, t, hx, a.symm ▸ color⟩
    · rintro ⟨x, a, t, hx, _⟩
      exact gap.left ⟨x, a, t, hx⟩
    · rintro ⟨x, a, t, hx, _⟩
      exact gap.right ⟨x, a, t, hx⟩
  · rintro a z ⟨x, rfl, rfl, hx, color⟩
    obtain ⟨b, hb, hit⟩ := cover.covers _ _ ⟨x, rfl, rfl, hx⟩
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, hit.1.symm ▸ color⟩, hit⟩

/-- The same cut formula holds on either side separately. -/
theorem side_count (old : Band.Cover (S.points M.exterior) G)
    (new : Band.Cover (S.points M.regular) F) (fin : M.cuts.Finite)
    (side : A → Prop) [DecidablePred side] :
    (F.filter fun b => side b.label).card = (G.filter fun b => side b.label).card +
      (fin.toFinset.filter fun x => side (S.carrier x)).card := by
  let D := fin.toFinset.filter fun x => side (S.carrier x)
  have sub (x : X) (hx : x ∈ D) : M.exterior x ∧ side (S.carrier x) := by
    obtain ⟨mem, col⟩ := Finset.mem_filter.mp hx
    exact ⟨(fin.mem_toFinset.mp mem).1, col⟩
  obtain ⟨U, cov, eq⟩ := S.cut_many (S.restrict old side) D sub
  have same : (fun x => (M.exterior x ∧ side (S.carrier x)) ∧ x ∉ D) =
      fun x => M.regular x ∧ side (S.carrier x) := by
    funext x
    simp only [D, Finset.mem_filter, Set.Finite.mem_toFinset, Matching.cuts,
      Set.mem_setOf_eq, Matching.regular]
    exact propext ⟨fun h => ⟨⟨h.1.1, fun e => h.2 ⟨⟨h.1.1, e⟩, h.1.2⟩⟩, h.1.2⟩,
      fun h => ⟨⟨h.1.1, h.2⟩, fun e => h.1.2 e.1.2⟩⟩
  rw [same] at cov
  rw [(S.restrict new side).unique cov]
  exact eq

open DiskCount

/-- The two original counts, the count of physical cuts in the component
list and the component profile suffice. All refined interval and pairing
equations follow from the return argument. -/
theorem disk_counts [Finite A] {xs : List Row} {jT jS : ℕ}
    (initial : Band.Cover (S.points M.exterior) G) (finite : {x | M.through x}.Finite)
    (src : A → Prop) [DecidablePred src] (profile : Profile xs jT jS)
    (triangle : (G.filter fun g => src g.label).card = 3 + jT)
    (square : (G.filter fun g => ¬ src g.label).card + total xs Row.split = 4 + jS)
    (cuts : (M.finite_cuts finite).toFinset.card = total xs Row.k) :
    ∃ (F : Finset (Band A)) (P : S.Pairing F), Band.Cover (S.points M.regular) F ∧
      Counts xs P.representatives.card jT jS (F.filter fun b => src b.label).card
        (F.filter fun b => ¬ src b.label).card := by
  obtain ⟨F, P, cover, count, _⟩ := S.exterior_returns initial finite
  have t := S.side_count initial cover (M.finite_cuts finite) src
  have s := S.side_count initial cover (M.finite_cuts finite) (fun a => ¬ src a)
  have old := Finset.card_filter_add_card_filter_not (s := G) (fun g => src g.label)
  have new := Finset.card_filter_add_card_filter_not (s := F) (fun g => src g.label)
  have pairs := P.count
  refine ⟨F, P, cover, profile, ?_, ?_, ?_, ?_⟩ <;> omega

end Straight

namespace Lines.Compatible
open DiskCount

/-- The number of representatives is determined by an actual return
pairing. The component identities and the original incidence counts are
still geometric inputs. The false label denotes the triangle. -/
theorem six_or_seven [Finite A] {L : Lines A} (H : L.Compatible)
    {xs : List Row} {jT jS : ℕ} (finite : L.stops.Finite)
    (profile : Profile xs jT jS)
    (triangle : ((L.bands L.outer).filter fun g => g.label.1 = false).card = 3 + jT)
    (square : ((L.bands L.outer).filter fun g => ¬ g.label.1 = false).card +
      total xs Row.split = 4 + jS)
    (cuts : (H.matching.finite_cuts (H.finite_through finite)).toFinset.card = total xs Row.k) :
    ∃ (F : Finset (Band (Label A))) (P : H.straight.Pairing F),
      Band.Cover (H.straight.points H.matching.regular) F ∧
      Counts xs P.representatives.card jT jS (F.filter fun g => g.label.1 = false).card
        (F.filter fun g => ¬ g.label.1 = false).card ∧
      (P.representatives.card = 6 ∨ P.representatives.card = 7) ∧ total xs Row.k ≤ 2 := by
  obtain ⟨U, P, cover, counts⟩ := H.straight.disk_counts H.starting (H.finite_through finite)
    (fun a => a.1 = false) profile triangle square cuts
  obtain ⟨bounds, cases⟩ := alternatives counts
  refine ⟨U, P, cover, counts, ?_, bounds.2.2.2⟩
  rcases cases with six | seven | exc
  · exact .inl six.1
  · exact .inr seven.1
  · exact .inl exc.1

end Lines.Compatible
end CurvedDudeney.Direct
