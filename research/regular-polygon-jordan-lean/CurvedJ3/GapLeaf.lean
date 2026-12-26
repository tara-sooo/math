import CurvedJ3.GapMachine
import CurvedJ3.GapLeafDisk
import CurvedJ3.GapLeafRows
import audit.GapBridge

/-! Soundness of the frozen independent finite leaf. The hypotheses are
mathematical data about the finite extracted layout: actual endpoints,
connectedness of the disk boundaries, equal band-end lengths and total side
lengths. No assumed bit mask, output of a search, `inside`, or `leaf=true`.
The independent statement `admitted_of_real_rims` then inserts this lemma
into the proof that the exhaustive checker does not discard a true witness. -/
namespace CurvedJ3.GapLeaf
open AuditGap GapMachine GapGeometry GapMasks GapLeafDisk GapLeafRows AuditPort

theorem leaf_true_of_geometry {L : Layout} {ps : List (Nat×Nat)}
    (hcap : (∀ p∈ps, (p.1<L.l ↔ p.2<L.l)) → L.bothNeg=true)
    (hends : ∀ p∈ps, ValidPair L p) (hwalk : DiskWalks L ps) (hlength : Lengths L ps) :
    leaf L ps=true := by
  classical
  let C := build_correct L ps hends
  have hcross : (build L ps).1=true ∨ L.bothNeg=true := by
    by_cases h : ∃ p∈ps,(p.1<L.l)≠(p.2<L.l)
    · exact Or.inl (C.cross.2 h)
    · push Not at h
      exact Or.inr (hcap fun p hp => Iff.of_eq (h p hp))
  exact pass_of_bounds hcross (GapLeafDisk.bounds C hwalk) (rows_pass hends C hlength)

/-- From certified actual words, an actual perfect matching (trace), boundary
walks and lengths to acceptance: unlike `admitted_if_real_bands`, no assumption
on the result of the imperative leaf is supplied. -/
theorem admitted_of_real_rims {sh : List Shape} {ys : List Occupancy}
    {a b : List Nat} {ps : List (Nat×Nat)} {c : Nat}
    (ha : List.Forall₂ (fun x y => ∃ u ≤ x.w, split x u=y) sh ys)
    (hca : a ∈ capWords (quotas sh ys true)) (hcb : b ∈ capWords (quotas sh ys false))
    (hc : c ≤ min (source ys) (target ys)) (hp : portTest ys c = true)
    (hlt : longTest ys c = true)
    (ht : Trace (layout 3 sh ys a b) (List.range (a.length+b.length)) [] ps)
    (hcap : (∀ p∈ps, (p.1<a.length ↔ p.2<a.length)) → (layout 3 sh ys a b).bothNeg=true)
    (he : ∀ p∈ps, ValidPair (layout 3 sh ys a b) p)
    (hw : DiskWalks (layout 3 sh ys a b) ps) (hm : Lengths (layout 3 sh ys a b) ps) :
    possible34 sh=true :=
  admitted_if_real_bands ha hca hcb hc hp hlt ht (leaf_true_of_geometry hcap he hw hm)
end CurvedJ3.GapLeaf
