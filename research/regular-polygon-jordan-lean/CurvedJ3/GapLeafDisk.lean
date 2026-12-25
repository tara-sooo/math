import CurvedJ3.GapMasks
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup

namespace CurvedJ3.GapLeafDisk
open AuditGap GapMachine GapGeometry GapMasks

private theorem contained {a b : Nat} (h : inside a b=true) {z : Nat} (hz : a.testBit z=true) : b.testBit z=true := by
  have e : a &&& b = a := by simpa [inside] using h
  have hh := congrArg (fun n : Nat => n.testBit z) e
  simpa [Nat.testBit_and,hz] using hh

def occurrences (L : Layout) (h : Nat) := (List.range L.k).filter (fun i => col L i == h)

/-- A disk supplies one connected boundary walk on the occurrences of its
color. The edge relation may be *strictly smaller* than the supergraph of the
checker, so no orientation choice is imposed on the geometric returns. -/
structure DiskWalks (L : Layout) (ps : List (Nat×Nat)) : Prop where
  total : ∀ h, L.sizes[h]?.getD 0=(occurrences L h).length
  walk : ∀ i j, i<L.k → j<L.k → col L i=col L j → L.neg[col L i]?.getD false=false →
    Relation.ReflTransGen (fun x y => ∃ p∈ps, allowed L p x y) i j

private theorem extra {L : Layout} {h : Nat} (a : List Nat) (H : a.length<(occurrences L h).length) :
    ∃ k, k<L.k ∧ col L k=h ∧ k∉a := by
  by_contra! q
  have hsub : occurrences L h ⊆ a := by
    intro k hmem
    have h' : k<L.k ∧ col L k=h := by simpa [occurrences] using hmem
    exact q _ h'.1 h'.2
  have hh : (occurrences L h).Nodup := List.Nodup.filter _ (List.nodup_range)
  exact (Nat.not_le_of_lt H) ((hh.subperm hsub).length_le)

/-- Precisely the two `inside` tests of the independent checker, derived
only from an actual connected walk and exact color counts. -/
theorem bounds {L : Layout} {ps : List (Nat×Nat)} {s : State} (C : Correct L ps s)
    (H : DiskWalks L ps) : Bounds L s.2.1 := by
  constructor
  · intro i hi hn hs
    have ht : [i].length < (occurrences L (col L i)).length := by rw [← H.total]; exact hs
    obtain ⟨k,hk,he,hne⟩ := extra [i] ht
    simp only [List.mem_singleton] at hne
    obtain ⟨x,z,hx,hed,out⟩ := path_exit (P:=(· = i)) (H.walk i k hi hk he.symm hn) rfl hne
    subst x
    by_contra! hh
    have hbit := contained (Bool.eq_true_of_not_eq_false hh) ((C.graph _ _).2 hed)
    exact out (by simpa [mask_bit,eq_comm] using hbit)
  · intro i j hij hj hn hcol hs
    have ht : [i,j].length < (occurrences L (col L i)).length := by rw [← H.total]; exact hs
    obtain ⟨k,hk,he,hne⟩ := extra [i,j] ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hne
    obtain ⟨x,z,hx,hed,out⟩ := path_exit (P:=fun t => t=i ∨ t=j)
      (H.walk i k (by omega) hk he.symm hn) (Or.inl rfl) hne
    by_contra! hh
    have inedge : (atN s.2.1 i ||| atN s.2.1 j).testBit z=true := by
      simp only [Nat.testBit_or,Bool.or_eq_true]
      rcases hx with h|h <;> subst x
      · exact Or.inl ((C.graph _ _).2 hed)
      · exact Or.inr ((C.graph _ _).2 hed)
    have hbit := contained (Bool.eq_true_of_not_eq_false hh) inedge
    have htwo : i=z ∨ j=z := by simpa only [Nat.testBit_or,mask_bit,Bool.or_eq_true,decide_eq_true_eq] using hbit
    exact out (htwo.imp Eq.symm Eq.symm)
end CurvedJ3.GapLeafDisk
