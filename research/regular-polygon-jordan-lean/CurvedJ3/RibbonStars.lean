import CurvedJ3.RibbonTree
import Mathlib.Logic.Equiv.Fin.Rotate

/-! An actual list of incident flags at each local star already carries the
single cyclic permutation required by the ribbon argument; no further
orbit-connectivity proof or choices of globally compatible directions. -/
namespace CurvedJ3.RibbonStars
open RibbonCut RibbonTree
variable {V B : Type*}

abbrev Flags (n : V → ℕ) := (v : V) × Fin (n v)

def diagram (n : V → ℕ) (port : B × Bool ↪ Flags n) : Diagram (Flags n) B V where
  rot := Equiv.sigmaCongrRight fun v => finRotate (n v)
  owner := Sigma.fst
  stay := fun _ => rfl
  port := port

/-- Any enumeration of the local disks' cyclic rim occurrences, including
arbitrary independent direction choices, gives the required `LocalCycles`.
Zero-valence vertices are harmless: they have no flag to be connected. -/
theorem local_cycles (n : V → ℕ) (port : B × Bool ↪ Flags n) : LocalCycles (diagram n port) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ he
  change v=w at he
  subst w
  letI := i.neZero
  let k := j-i
  let inc (a : Fin (n v)) : Flags n := ⟨v,a⟩
  have h : Function.Semiconj inc (finRotate (n v)) (diagram n port).rot := fun _ => rfl
  refine ⟨k.val,?_⟩
  calc ((diagram n port).rot^[k.val]) ⟨v,i⟩ = inc (((finRotate (n v))^[k.val]) i) :=
          (h.iterate_right k.val i).symm
       _ = ⟨v,j⟩ := by
          rw [←finCycle_eq_finRotate_iterate (k:=k),finCycle_apply]
          simp [inc,k]

end CurvedJ3.RibbonStars
