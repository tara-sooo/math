import CurvedJ3.RibbonCut
import CurvedJ3.RibbonIncidence

/-! # A connected finite ribbon tree has one physical boundary cycle
The local disk rotation and the Euler budget are the only global input. No
acyclicity of the simple graph, uniqueness of the boundary, or orientability
is assumed. The target equivalence can be the actual boundary path relation
or any of its images (in particular the gap checker graph).
-/
namespace CurvedJ3.RibbonTree
open RibbonCut RibbonIncidence

variable {F B V : Type*} (D : Diagram F B V)

abbrev incidence := graph (fun b => D.owner (D.start b false)) (fun b => D.owner (D.start b true))

def LocalCycles := ∀ f g : F, D.owner f = D.owner g → ∃ n : ℕ, (D.rot^[n]) f = g

/-- All marked occurrences lie on the same actual boundary if each vertex
has one cyclic link, and the connected labeled strips number `#vertices−1`. -/
theorem one_boundary [Fintype F] [Fintype B] [Finite V] (R : Setoid F)
    (real : Sides D R) (localC : LocalCycles D) (conn : (incidence D).Connected)
    (euler : Nat.card B+1=Nat.card V) (x y : F) : R.r x y := by
  have cut (b : B) : CutAt D b := cuts_of_euler _ _ conn euler b
  have rim := all_rim_steps D R real cut
  have same {f g : F} (o : D.owner f = D.owner g) : R.r f g := by
    obtain ⟨n,he⟩ := localC f g o
    rw [←he]; clear he
    induction n with
    | zero => exact R.iseqv.refl f
    | succ n ih => rw [Function.iterate_succ_apply']; exact R.iseqv.trans ih (rim _)
  let P (v : V) := ∃ z, D.owner z = v ∧ R.r x z
  have atFlag (f : F) : P (D.owner f) ↔ R.r x f :=
    ⟨fun ⟨_,e,s⟩ => R.iseqv.trans s (same e),fun h => ⟨f,rfl,h⟩⟩
  have across (b : B) : R.r (D.start b false) (D.start b true) := by
    rcases real.band b with h|h
    · exact h.1
    · exact R.iseqv.trans h.1 (R.iseqv.symm (rim _))
  have each (b : B) : P (D.owner (D.start b false)) ↔ P (D.owner (D.start b true)) := by
    rw [atFlag,atFlag]; exact ⟨fun h => R.iseqv.trans h (across b),
                              fun h => R.iseqv.trans h (R.iseqv.symm (across b))⟩
  have full : P (D.owner x) ↔ P (D.owner y) := propagate (T:=fun v w => P v ↔ P w)
    ⟨fun _ => Iff.rfl,fun h => h.symm,fun h k => h.trans k⟩ each (conn _ _)
  exact (atFlag y).mp (full.mp ⟨x,rfl,R.iseqv.refl x⟩)

end CurvedJ3.RibbonTree
