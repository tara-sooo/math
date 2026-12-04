import CurvedDudeney.Delta.Alternating

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta

/-- The two slot transports form involutions on occurrences with bits. -/
def slotC {D : Three} {G : RetainedDiagram D}
    (e : Occurrence G × Bool) : Occurrence G × Bool :=
  (congruent e.1, e.2)

def slotI {D : Three} {G : RetainedDiagram D}
    (O : Overlap G) (e : Occurrence G × Bool) : Occurrence G × Bool :=
  (O.twin e.1, if O.flip e.1 then !e.2 else e.2)

theorem slotC_involutive {D : Three} {G : RetainedDiagram D} :
    Function.Involutive (@slotC D G) := by
  rintro ⟨e,b⟩
  apply Prod.ext
  · exact congruent_involutive e
  · rfl

theorem slotI_involutive {D : Three} {G : RetainedDiagram D}
    (O : Overlap G) : Function.Involutive (slotI O) := by
  rintro ⟨e,b⟩
  apply Prod.ext
  · exact O.involution e
  · change (if O.flip (O.twin e) then !(if O.flip e then !b else b)
      else if O.flip e then !b else b) = b
    rw [O.bitSymmetric]
    cases h : O.flip e <;> cases b <;> simp [h]

/-- The lifted slot path projects to precisely the edge path used by
the first-stop construction; both initial bits use that path. -/
theorem slotWalk_eq {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (x : Occurrence G) (b : Bool) (n : ℕ) :
    alternatingWalk slotC (slotI O) (x,b) n =
      (alternatingWalk congruent O.twin x n, pathBit O x b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [alternatingWalk_step, ih, alternatingWalk_step]
    by_cases h : n % 2 = 0
    · simp [h, pathBit, slotC]
    · simp [h, pathBit, slotI]

theorem pathBit_reverse {D : Three} {G : RetainedDiagram D}
    (O : Overlap G) (x : Occurrence G) (n : ℕ) (hn : n % 2 = 1) (b : Bool) :
    pathBit O (alternatingWalk congruent O.twin x n) (pathBit O x b n) n = b := by
  have h := alternatingWalk_reverse slotC (slotI O) slotC_involutive
    (slotI_involutive O) (x,b) n hn n (le_refl _)
  rw [Nat.sub_self, alternatingWalk_zero, slotWalk_eq O x b n, slotWalk_eq] at h
  exact congrArg Prod.snd h

theorem pathBit_complement {D : Three} {G : RetainedDiagram D}
    (O : Overlap G) (x : Occurrence G) (b : Bool) (n : ℕ) :
    pathBit O x (!b) n = !(pathBit O x b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pathBit]
    split
    · exact ih
    · split
      · rw [ih]
      · exact ih

theorem occurrencePath_length_partner {D : Three} {G : RetainedDiagram D}
    (O : Overlap G) (x : FixedOf O.twin) :
    (occurrencePath O (occurrencePartner O x)).length = (occurrencePath O x).length := by
  let p := firstStop congruent O.twin congruent_involutive O.involution x.val x.property
  let y := occurrencePartner O x
  let q := firstStop congruent O.twin congruent_involutive O.involution y.val y.property
  let r : FirstStop congruent O.twin y.val :=
    p.reverse congruent_involutive O.involution x.property
  exact q.length_unique r

theorem occurrencePath_bit_reverse {D : Three} {G : RetainedDiagram D}
    (O : Overlap G) (x : FixedOf O.twin) (b : Bool) :
    (occurrencePath O (occurrencePartner O x)).bit
      (occurrencePath O (occurrencePartner O x)).length
      ((occurrencePath O x).bit (occurrencePath O x).length b) = b := by
  rw [occurrencePath_length_partner]
  exact pathBit_reverse O x.val (occurrencePath O x).length
    (occurrencePath O x).oddLength b

theorem occurrencePath_bit_complement {D : Three} {G : RetainedDiagram D}
    (O : Overlap G) (x : FixedOf O.twin) (b : Bool) :
    (occurrencePath O x).bit (occurrencePath O x).length (!b) =
      !((occurrencePath O x).bit (occurrencePath O x).length b) :=
  pathBit_complement O x.val b (occurrencePath O x).length

def slotEncode (flip b : Bool) : Bool := if flip then !b else b

theorem slotEncode_self (flip b : Bool) : slotEncode flip (slotEncode flip b) = b := by
  cases flip <;> cases b <;> rfl

theorem slotEncode_not (flip b : Bool) : slotEncode flip (!b) = !(slotEncode flip b) := by
  cases flip <;> cases b <;> rfl

variable {D : Three} {G : RetainedDiagram D} {M : Model}
    (O : Overlap G) (e : Fin M.leaves.length ≃ FixedOf O.twin)

def mateIndex (i : Fin M.leaves.length) : Fin M.leaves.length :=
  e.symm (occurrencePartner O (e i))

theorem mateIndex_apply (i : Fin M.leaves.length) :
    e (mateIndex O e i) = occurrencePartner O (e i) :=
  e.apply_symm_apply _

theorem mateIndex_involutive (i : Fin M.leaves.length) :
    mateIndex O e (mateIndex O e i) = i := by
  unfold mateIndex
  rw [Equiv.apply_symm_apply, occurrencePartner_involutive, Equiv.symm_apply_apply]

theorem mateIndex_ne (i : Fin M.leaves.length) : mateIndex O e i ≠ i := by
  intro h
  have he := congrArg e h
  rw [mateIndex_apply] at he
  exact occurrencePartner_ne O (e i) he

variable (flip : Fin M.leaves.length → Bool)

/-- Start in the model orientation, lift along the actual path, and
decode in the mate's orientation. -/
def transportBit (i : Fin M.leaves.length) (b : Bool) : Bool :=
  slotEncode (flip (mateIndex O e i))
    ((occurrencePath O (e i)).bit (occurrencePath O (e i)).length (slotEncode (flip i) b))

theorem transportBit_complement (i : Fin M.leaves.length) (b : Bool) :
    transportBit O e flip i (!b) = !(transportBit O e flip i b) := by
  unfold transportBit
  rw [slotEncode_not, occurrencePath_bit_complement, slotEncode_not]

theorem transportBit_inverse (i : Fin M.leaves.length) (b : Bool) :
    transportBit O e flip (mateIndex O e i) (transportBit O e flip i b) = b := by
  simp only [transportBit, mateIndex_involutive, mateIndex_apply, slotEncode_self]
  rw [occurrencePath_bit_reverse, slotEncode_self]

theorem transportBit_as_flip (i : Fin M.leaves.length) (b : Bool) :
    transportBit O e flip i b = slotEncode (transportBit O e flip i false) b := by
  cases b with
  | false => cases transportBit O e flip i false <;> rfl
  | true =>
    have h := transportBit_complement O e flip i false
    change transportBit O e flip i true = !(transportBit O e flip i false) at h
    rw [h]
    cases transportBit O e flip i false <;> rfl

theorem transportBit_symmetric (i : Fin M.leaves.length) :
    transportBit O e flip (mateIndex O e i) false = transportBit O e flip i false := by
  have h := transportBit_inverse O e flip i false
  rw [transportBit_as_flip O e flip (mateIndex O e i)
    (transportBit O e flip i false)] at h
  cases h₁ : transportBit O e flip i false <;>
    cases h₂ : transportBit O e flip (mateIndex O e i) false <;>
    simp_all [slotEncode]

/-- The common Pairing is obtained from the SAME overlap involution,
leaf bijection and orientation bits, with no arbitrary mate choices. -/
def pairingFromDiagram : Pairing M where
  mate := mateIndex O e
  reverseEnds := fun i => transportBit O e flip i false
  involution := mateIndex_involutive O e
  noFixed := mateIndex_ne O e
  symmetricBits := transportBit_symmetric O e flip

theorem pairingFromDiagram_pathFinish (i : Fin M.leaves.length) :
    (occurrencePath O (e i)).edge (occurrencePath O (e i)).length =
      (e ((pairingFromDiagram O e flip).mate i)).val := by
  rw [occurrencePath_finish]
  change (occurrencePartner O (e i)).val = (e (mateIndex O e i)).val
  rw [mateIndex_apply]

/-- The exact endpoint-bit equality required by FiniteWitness.pathSlots.
Both bits are read from the single path used for the mate. -/
theorem pairingFromDiagram_pathSlots (i : Fin M.leaves.length) (b : Bool) :
    (occurrencePath O (e i)).bit (occurrencePath O (e i)).length (slotEncode (flip i) b) =
      slotEncode (flip ((pairingFromDiagram O e flip).mate i))
        (slotEncode ((pairingFromDiagram O e flip).reverseEnds i) b) := by
  have h := transportBit_as_flip O e flip i b
  change slotEncode (flip (mateIndex O e i))
      ((occurrencePath O (e i)).bit (occurrencePath O (e i)).length (slotEncode (flip i) b)) =
    slotEncode (transportBit O e flip i false) b at h
  have hh := congrArg (slotEncode (flip (mateIndex O e i))) h
  simpa only [slotEncode_self] using hh

end CurvedDudeney.Delta
