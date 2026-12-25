import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Boundary of an unoriented finite tree of disk ribbons

Flags are cyclic occurrences on the constituent disks, *not* geometric point
labels. A rectangular band removes two disjoint rim intervals and replaces
them by its two other sides. The two ends may be joined either way. A bridge
cut in the incidence multigraph forces each removed interval's two endpoints
to remain on the same actual boundary. Proof: the changes in the indicator of
any actual boundary component telescope in `ZMod 2` around the disks on one
side of the cut. All the bands internal to that side contribute twice.
-/
namespace CurvedJ3.RibbonCut

structure Diagram (F B V : Type*) where
  rot : Equiv.Perm F
  owner : F → V
  stay : ∀ f, owner (rot f) = owner f
  port : B × Bool ↪ F

variable {F B V : Type*} (D : Diagram F B V)

abbrev Diagram.start (b : B) (side : Bool) : F := D.port (b,side)

def CutAt (b : B) : Prop := ∃ S : V → Bool,
  S (D.owner (D.start b false)) ≠ S (D.owner (D.start b true)) ∧
  ∀ a ≠ b, S (D.owner (D.start a false)) = S (D.owner (D.start a true))

/-- The real boundary arcs and real band sides; the disjunction permits a
reflection at either end of a band. No transitive connectivity assumption. -/
structure Sides (R : Setoid F) : Prop where
  free : ∀ f, f ∉ Set.range D.port → R.r f (D.rot f)
  band : ∀ b, let p := D.start b false; let q := D.start b true
              (R.r p q ∧ R.r (D.rot p) (D.rot q)) ∨
                (R.r p (D.rot q) ∧ R.r (D.rot p) q)

private theorem double_zero (x : ZMod 2) : x+x=0 := by
  calc x+x = x+(-x) := by rw [ZMod.neg_eq_self_mod_two]
       _ = 0 := add_neg_cancel x

private theorem cut_delta [Fintype F] [Fintype B] (c : F → ZMod 2)
    (free : ∀ f, f ∉ Set.range D.port → c (D.rot f) = c f)
    (ends : ∀ b, c (D.rot (D.start b false)) - c (D.start b false) =
      c (D.rot (D.start b true)) - c (D.start b true))
    {b : B} (cut : CutAt D b) : c (D.rot (D.start b false)) = c (D.start b false) := by
  classical
  obtain ⟨S,sep,other⟩ := cut
  let d (f : F) := c (D.rot f) - c f
  let g (f : F) := if S (D.owner f) then d f else 0
  let t (f : F) := if S (D.owner f) then c f else 0
  have telescopes : ∑ f, g f = 0 := by
    have term (f : F) : g f = t (D.rot f) - t f := by
      simp only [g,t,D.stay]; cases S (D.owner f) <;> simp [d]
    simp_rw [term]; rw [Finset.sum_sub_distrib, Equiv.sum_comp D.rot t,sub_self]
  have ports : ∑ f, g f = ∑ a : B, (g (D.start a true) + g (D.start a false)) := by
    calc ∑ f, g f = ∑ f ∈ Finset.univ.map D.port, g f := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro f _ hf
          have h : f ∉ Set.range D.port := by
            rintro ⟨x,rfl⟩; exact hf (Finset.mem_map.mpr ⟨x,Finset.mem_univ x,rfl⟩)
          simp [g,d,free f h]
         _ = ∑ x : B × Bool, g (D.port x) := Finset.sum_map _ _ _
         _ = _ := by rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
  have vanished (a : B) (hab : a ≠ b) : g (D.start a true) + g (D.start a false) = 0 := by
    simp only [g,other a hab]; cases S (D.owner (D.start a true)) <;> simp [d,ends a,double_zero]
  have isolated : g (D.start b true) + g (D.start b false) = d (D.start b false) := by
    cases hs : S (D.owner (D.start b false)) <;> cases ht : S (D.owner (D.start b true)) <;>
      simp_all [g,d]
  have : d (D.start b false)=0 := by
    rw [ports,Finset.sum_eq_single b (fun a _ h => vanished a h) (by simp),isolated] at telescopes
    exact telescopes
  exact sub_eq_zero.mp this

/-- A missing rim interval, whether or not attached in reversed direction,
remains connected in the actual boundary as soon as its band is a bridge. -/
theorem all_rim_steps [Fintype F] [Fintype B] (R : Setoid F) (real : Sides D R)
    (cuts : ∀ b, CutAt D b) (x : F) : R.r x (D.rot x) := by
  classical
  let c (y : F) : ZMod 2 := if R.r x y then 0 else 1
  have inv {a b : F} (h : R.r a b) : c a = c b := by
    have : R.r x a ↔ R.r x b := ⟨fun h₁ => R.iseqv.trans h₁ h,
      fun h₁ => R.iseqv.trans h₁ (R.iseqv.symm h)⟩
    simp only [c, this]
  have free (f : F) (hf : f ∉ Set.range D.port) : c (D.rot f) = c f := (inv (real.free f hf)).symm
  have ends (b : B) : c (D.rot (D.start b false)) - c (D.start b false) =
      c (D.rot (D.start b true)) - c (D.start b true) := by
    rcases real.band b with ⟨s,t⟩|⟨s,t⟩
    · rw [inv s,inv t]
    · rw [inv s,inv t,sub_eq_add_neg,sub_eq_add_neg,ZMod.neg_eq_self_mod_two,
        ZMod.neg_eq_self_mod_two,add_comm]
  have all (f : F) : c (D.rot f) = c f := by
    by_cases hf : f ∈ Set.range D.port
    · obtain ⟨⟨b,s⟩,rfl⟩ := hf
      have e := cut_delta D c free ends (cuts b)
      cases s with
      | false => exact e
      | true => apply sub_eq_zero.mp; rw [← ends b,e,sub_self]
    · exact free f hf
  have h := all x
  by_contra hn; simp [c,hn] at h

end CurvedJ3.RibbonCut
