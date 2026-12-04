import CurvedDudeney.Delta.RoundTwoProjection

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta

def taggedToken {R : Type} (edge : R → Zeta.DirectedEdge) (a : R) : TaggedEdge R :=
  ⟨[a], edge a⟩

/-- The entire cancellation inventory follows from an actual involution
on a finite list of raw IDs. This theorem does not pair by coordinates. -/
theorem cancel_involution {R : Type} [DecidableEq R] {K : Subfield ℝ}
    {fa : List R → List R → Zeta.Point → Zeta.Point → Zeta.Point → Prop}
    {ta : R → R → Zeta.Point → Zeta.Point → Prop}
    (twin : R → R) (inv : Function.Involutive twin)
    (edge : R → Zeta.DirectedEdge)
    (opposite : ∀ a, twin a ≠ a → edge (twin a) = ((edge a).2,(edge a).1))
    (valid : ∀ a, twin a ≠ a → ta a (twin a) (edge a).1 (edge a).2)
    (xs : List R) (nodup : xs.Nodup)
    (closed : ∀ a ∈ xs, twin a ∈ xs) :
    TaggedRewrite K fa ta (xs.map (taggedToken edge))
      ((xs.filter fun a => decide (twin a = a)).map (taggedToken edge)) := by
  classical
  suffices H : ∀ n (ys : List R), ys.length ≤ n → ys.Nodup →
      (∀ a ∈ ys, twin a ∈ ys) →
      TaggedRewrite K fa ta (ys.map (taggedToken edge))
        ((ys.filter fun a => decide (twin a = a)).map (taggedToken edge)) by
    exact H xs.length xs le_rfl nodup closed
  intro n
  induction n with
  | zero =>
    intro xs hlen _ _
    have he : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst xs
    exact .refl _
  | succ n ih =>
    intro xs hlen nodup closed
    cases xs with
    | nil => exact .refl _
    | cons a xs =>
      have ha : a ∉ xs := (List.nodup_cons.mp nodup).1
      have hn : xs.Nodup := (List.nodup_cons.mp nodup).2
      by_cases he : twin a = a
      · have hc : ∀ b ∈ xs, twin b ∈ xs := by
          intro b hb
          have h := closed b (by simp [hb])
          rcases List.mem_cons.mp h with h | h
          · have hba : b = a := inv.injective (h.trans he.symm)
            exact False.elim (ha (hba ▸ hb))
          · exact h
        have ih' := ih xs (by simpa using hlen) hn hc
        have h := taggedRewrite_context ih' [taggedToken edge a] []
        simpa [he] using h
      · have hb : twin a ∈ xs := by
          have h := closed a (by simp)
          exact (List.mem_cons.mp h).resolve_left he
        let ys := xs.erase (twin a)
        have hyn : ys.Nodup := List.erase_sublist.nodup hn
        have hyc : ∀ b ∈ ys, twin b ∈ ys := by
          intro b hb'
          obtain ⟨hbt,hbx⟩ := hn.mem_erase_iff.mp hb'
          have h := closed b (by simp [hbx])
          have hba : twin b ≠ a := by
            intro h'
            have : b = twin a := inv.injective (h'.trans (inv a).symm)
            exact hbt this
          have hbb : twin b ≠ twin a := fun h' => ha (inv.injective h' ▸ hbx)
          exact hn.mem_erase_iff.mpr ⟨hbb,(List.mem_cons.mp h).resolve_left hba⟩
        have hylen : ys.length ≤ n := (List.length_erase_le (a := twin a) (l := xs)).trans (by simpa using hlen)
        have ih' := ih ys hylen hyn hyc
        have perm : xs.Perm (twin a :: ys) := List.perm_cons_erase hb
        have hperm : (a :: xs).Perm (a :: twin a :: ys) := perm.cons a
        apply TaggedRewrite.trans (.perm (hperm.map (taggedToken edge)))
        have hc : TaggedRewrite K fa ta
            ((a :: twin a :: ys).map (taggedToken edge))
            (ys.map (taggedToken edge)) := by
          have h := TaggedRewrite.twin (K := K) (flatAllowed := fa) (twinAllowed := ta)
            [] (ys.map (taggedToken edge)) a (twin a) (edge a).1 (edge a).2 (valid a he)
          simpa only [List.nil_append, List.map_cons, taggedToken, opposite a he,
            Prod.mk.eta] using h
        apply TaggedRewrite.trans hc
        apply TaggedRewrite.trans ih'
        have hbnot : twin (twin a) ≠ twin a := by rw [inv]; exact Ne.symm he
        have hp := perm.filter (fun t => decide (twin t = t))
        have hp' : (xs.filter fun t => decide (twin t = t)).Perm
            (ys.filter fun t => decide (twin t = t)) := by
          simpa [hbnot] using hp
        apply TaggedRewrite.perm
        simpa [he] using hp'.symm.map (taggedToken edge)
  
section ActualRaw
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
  {P : RetainedProvenance B G O} {c : Placement}
  (A : RawProjectionData P c)

/-- Reverse the path position as well as the raw occurrence. Invalid
tokens are fixed and never appear in the finite raw inventory. -/
def rawTokenMate (a : RawToken B c) : RawToken B c := by
  classical
  exact if a.2 < (A.path a.1).length ∧ B.twin c a.1 ≠ a.1 then
    (B.twin c a.1, (A.path a.1).length - 1 - a.2) else a

theorem rawTwin_length (i : Fin (B.rawCount c)) :
    (A.path (B.twin c i)).length = (A.path i).length := by
  by_cases h : B.twin c i = i
  · rw [h]
  · rw [A.pairedPath i h]
    simp

theorem rawTokenMate_valid (a : RawToken B c)
    (ha : a.2 < (A.path a.1).length) :
    (rawTokenMate A a).2 < (A.path (rawTokenMate A a).1).length := by
  unfold rawTokenMate
  split
  · rw [rawTwin_length]
    omega
  · exact ha

theorem rawTokenMate_involutive : Function.Involutive (rawTokenMate A) := by
  classical
  rintro ⟨i,n⟩
  by_cases h : n < (A.path i).length ∧ B.twin c i ≠ i
  · have ht := rawTwin_length A i
    have hinv := B.twinInvolution c i
    have hne : B.twin c (B.twin c i) ≠ B.twin c i := by
      rw [hinv]
      exact Ne.symm h.2
    have hb : (A.path i).length - 1 - n < (A.path (B.twin c i)).length := by
      rw [ht]
      omega
    unfold rawTokenMate
    rw [if_pos h]
    change (if (A.path i).length - 1 - n < (A.path (B.twin c i)).length ∧
      B.twin c (B.twin c i) ≠ B.twin c i then
        (B.twin c (B.twin c i), (A.path (B.twin c i)).length - 1 -
          ((A.path i).length - 1 - n)) else
        (B.twin c i, (A.path i).length - 1 - n)) = (i,n)
    rw [if_pos ⟨hb,hne⟩,hinv,ht]
    congr 1
    omega
  · unfold rawTokenMate
    rw [if_neg h]
    exact if_neg h

theorem rawTokenMate_fixed_iff (a : RawToken B c)
    (ha : a.2 < (A.path a.1).length) :
    rawTokenMate A a = a ↔ B.twin c a.1 = a.1 := by
  classical
  unfold rawTokenMate
  by_cases h : B.twin c a.1 = a.1
  · simp [h]
  · rw [if_pos ⟨ha,h⟩]
    exact ⟨fun he => congrArg Prod.fst he, fun he => (h he).elim⟩

def rawTokenEdge (a : RawToken B c) : Zeta.DirectedEdge :=
  ((A.path a.1)[a.2]?).getD ((0,0),(0,0))

theorem rawTokenEdge_eq (a : RawToken B c) (ha : a.2 < (A.path a.1).length) :
    (A.path a.1)[a.2]? = some (rawTokenEdge A a) := by
  unfold rawTokenEdge
  rw [List.getElem?_eq_getElem ha]
  rfl

/-- The reverse index in the actual matched path, with no coordinate
matching search, gives the opposite directed edge. -/
theorem rawToken_reverse_get (a : RawToken B c)
    (ha : a.2 < (A.path a.1).length) (h : B.twin c a.1 ≠ a.1) :
    (A.path (B.twin c a.1))[(A.path a.1).length - 1 - a.2]? =
      some ((rawTokenEdge A a).2,(rawTokenEdge A a).1) := by
  rw [A.pairedPath a.1 h, List.getElem?_map]
  have hi : (A.path a.1).length - 1 - a.2 + a.2 + 1 = (A.path a.1).length := by omega
  rw [List.getElem?_reverse' hi, rawTokenEdge_eq A a ha]
  rfl

theorem rawTokenMate_allowed (a : RawToken B c)
    (hne : rawTokenMate A a ≠ a) :
    A.TwinAllowed a (rawTokenMate A a) (rawTokenEdge A a).1 (rawTokenEdge A a).2 := by
  classical
  have hh : a.2 < (A.path a.1).length ∧ B.twin c a.1 ≠ a.1 := by
    by_contra h
    apply hne
    exact if_neg h
  have hm : rawTokenMate A a = (B.twin c a.1,(A.path a.1).length-1-a.2) := if_pos hh
  unfold RawProjectionData.TwinAllowed
  refine ⟨?_,?_,?_,?_,hh.1,rawTokenMate_valid A a hh.1,?_⟩
  · simpa only [Prod.mk.eta] using rawTokenEdge_eq A a hh.1
  · rw [hm]
    exact rawToken_reverse_get A a hh.1 hh.2
  · rw [hm]
  · rw [hm]
    exact Ne.symm hh.2
  · rw [hm]
    omega

theorem rawTokenMate_opposite (a : RawToken B c) (hne : rawTokenMate A a ≠ a) :
    rawTokenEdge A (rawTokenMate A a) = ((rawTokenEdge A a).2,(rawTokenEdge A a).1) := by
  have h := (rawTokenMate_allowed A a hne).2.1
  unfold rawTokenEdge
  rw [h]
  rfl

/-- Cancellation of every internal raw subedge, leaving precisely the
exterior raw subedges. The list contains actual raw occurrence IDs and
each path index exactly once. No geometric coincidence is used to
choose a partner. -/
theorem cancel_actual_raw (K : Subfield ℝ) (xs : List (RawToken B c))
    (hn : xs.Nodup)
    (hxs : ∀ a, a ∈ xs ↔ a.2 < (A.path a.1).length) :
    TaggedRewrite K A.FlatAllowed A.TwinAllowed
      (xs.map (taggedToken (rawTokenEdge A)))
      ((xs.filter fun a => decide (B.twin c a.1 = a.1)).map
        (taggedToken (rawTokenEdge A))) := by
  classical
  have h := cancel_involution (K := K) (fa := A.FlatAllowed) (ta := A.TwinAllowed)
    (rawTokenMate A) (rawTokenMate_involutive A) (rawTokenEdge A)
    (rawTokenMate_opposite A) (rawTokenMate_allowed A) xs hn
    (fun a ha => (hxs _).2 (rawTokenMate_valid A a ((hxs a).1 ha)))
  have he : (xs.filter fun a => decide (rawTokenMate A a = a)) =
      (xs.filter fun a => decide (B.twin c a.1 = a.1)) := by
    apply List.filter_congr
    intro a ha
    have hiff := rawTokenMate_fixed_iff A a ((hxs a).1 ha)
    by_cases hf : B.twin c a.1 = a.1
    · simp [hf, hiff.mpr hf]
    · have hg : rawTokenMate A a ≠ a := fun h => hf (hiff.mp h)
      simp [hf, hg]
  rw [he] at h
  exact h

end ActualRaw

end CurvedDudeney.Delta
