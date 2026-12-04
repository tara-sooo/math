import CurvedDudeney.SharedChecker
import CurvedDudeney.Epsilon.RoundTwoHints

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

/-- The masks are untrusted hints; only checkSupport establishes validity. -/
abbrev DualHint := ℕ × ℕ × Bool × List ℤ

def hintsFor (M : Model) : List DualHint :=
  if M.rows = 7 then r2Hints7 else if M.rows = 8 then r2Hints8 else r2Hints9

def hintMayWork (key : ℕ) (h : DualHint) : Bool :=
  (key &&& h.1 == 0) && (h.2.2.1 || (key &&& h.2.1 != 0))

def chooseHint (key : ℕ) (hs : List DualHint) : Option (List ℤ) :=
  (hs.find? (hintMayWork key)).map (fun h => h.2.2.2)

def compactReject (M : Model) (wf : M.WellFormed) (hs : List DualHint)
    (ps : List (PairCode M)) : Bool :=
  let S := pairSupport M wf ps
  match chooseHint (supportKey M S) hs with
  | none => false
  | some y => checkSupport M (rawY M y) S

theorem compactReject_sound (M : Model) (P : Pairing M) (wf : M.WellFormed)
    (hs : List DualHint) (ps : List (PairCode M))
    (henc : Encodes M P ps) (h : compactReject M wf hs ps = true) :
    ¬ PositiveMetric P := by
  unfold compactReject at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i y _
    exact dualSound M P (rawY M y) wf (checkSupport_sound M P wf (rawY M y)
      (pairSupport M wf ps) (pairSupport_exact M P wf ps henc) h)

/-- Reference traversal with compressed lookup. This definition is retained
to measure the impact of certificate compression independently of cover changes. -/
def compactCheckModel (M : Model) : Bool :=
  if h : wfCheck M = true then
    let wf := (wfCheck_iff M).mp h
    (modelPartitions M).all (fun blocks =>
      !partitionPositive M blocks ||
      pairCheck (allowedPair M blocks) (eventsCheck M)
        (fun ps => paletteReject M blocks ps || compactReject M wf (hintsFor M) ps)
        M.leaves.length (List.finRange M.leaves.length) [])
  else true

theorem compactCheckModel_sound (M : Model)
    (h : compactCheckModel M = true) (C : Cover M) (P : Pairing M)
    (ha : Admissible M C P) (hm : PositiveMetric P) : Events P := by
  have hw := (wfCheck_iff M).mpr ha.1
  unfold compactCheckModel at h
  rw [dif_pos hw] at h
  obtain ⟨blocks,hblocks,hfib,hcov⟩ := modelPartitions_complete M C P ha
  have hcheck := List.all_eq_true.mp h blocks hblocks
  have hp := partitionPositive_of_admissible M C P ha blocks hfib hcov
  simp only [hp,Bool.not_true,Bool.false_or] at hcheck
  apply pairCheck_sound M P (allowedPair M blocks) (eventsCheck M)
    (fun ps => paletteReject M blocks ps || compactReject M ha.1 (hintsFor M) ps) (Events P)
    (allowedPair_of_admissible M C P ha blocks hfib hcov)
    (fun ps hmatch he => eventsCheck_sound M P ps hmatch he)
    (fun ps henc hf => by
      simp only [Bool.or_eq_true] at hf
      rcases hf with hbad | hdual
      · exact False.elim (paletteReject_sound M C P ha blocks hfib ps henc hbad)
      · exact False.elim (compactReject_sound M P ha.1 (hintsFor M) ps henc hdual hm))
    M.leaves.length (List.finRange M.leaves.length) []
    (by simp) (by simp) (by simp [Matches]) (by simp) hcheck

#print axioms compactReject_sound
#print axioms compactCheckModel_sound

end CurvedDudeney.Epsilon
