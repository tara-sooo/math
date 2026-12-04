import CurvedDudeney.Finite

set_option autoImplicit false
namespace CurvedDudeney

/-- Executable input to Delta's generator; each side includes its initial tip. -/
structure SideWord where
  tipPorts : ℕ
  openSidePorts : List ℕ
  deriving DecidableEq, Repr

structure PortWord where
  sides : List SideWord
  deriving DecidableEq, Repr

structure RunSpec where
  endpoints : ℕ × ℕ
  passes : List ℕ
  stopOnPositive : List Bool
  deriving DecidableEq, Repr

structure RawCover where
  blocks : List ℕ
  deriving DecidableEq, Repr

structure RawPairing where
  mates : List ℕ
  reverseEnds : List Bool
  deriving DecidableEq, Repr

structure TernaryDual where
  entries : List ℤ
  deriving DecidableEq, Repr

def RawCover.check (n : ℕ) (C : RawCover) : Bool :=
  C.blocks.length == n && C.blocks.all (fun j => j < n)

def RawPairing.check (n : ℕ) (P : RawPairing) : Bool :=
  P.mates.length == n && P.reverseEnds.length == n &&
  (List.range n).all (fun i =>
    let j := P.mates[i]!
    j < n && j != i && P.mates[j]! == i &&
      P.reverseEnds[j]! == P.reverseEnds[i]!)

def TernaryDual.check (n : ℕ) (Y : TernaryDual) : Bool :=
  Y.entries.length == n && Y.entries.all (fun z => -1 ≤ z && z ≤ 1)

/-- The finite decoders' proof obligation: validation must recover the same
indices and endpoint bits rather than just some abstract pairing. -/
def DecodePairing : Prop :=
  ∀ (M : Model) (raw : RawPairing), raw.check M.leaves.length = true →
    ∃ P : Pairing M, ∀ i,
      (P.mate i).val = raw.mates[i.val]! ∧
      P.reverseEnds i = raw.reverseEnds[i.val]!

def DecodeCover : Prop :=
  ∀ (M : Model) (raw : RawCover), raw.check M.degrees.length = true →
    ∃ C : Cover M, ∀ i, (C.block i).val = raw.blocks[i.val]!

/-- These small tests reduce in Lean's kernel; they are NOT the full checker. -/
theorem rawPairing_smoke :
    (RawPairing.mk [1,0] [true,true]).check 2 = true := by decide

theorem rawPairing_rejectFixed :
    (RawPairing.mk [0] [false]).check 1 = false := by decide

theorem rawDual_smoke :
    (TernaryDual.mk [-1,0,1]).check 3 = true := by decide

end CurvedDudeney
