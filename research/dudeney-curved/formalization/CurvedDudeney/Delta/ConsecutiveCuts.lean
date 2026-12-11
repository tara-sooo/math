import CurvedDudeney.Delta.RoundTwoPartition

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Delta

/-- Every cut except the last is the first endpoint of exactly one
consecutive interval. This counts the intervals without choosing a
particular arrangement of the cutpoint list. -/
theorem cutIntervals_card_add_one (s : Finset ℝ) (hs : s.Nonempty) :
    (cutIntervals s).card + 1 = s.card := by
  classical
  let m := s.max' hs
  have hm : m ∈ s := Finset.max'_mem s hs
  let f : {p : ℝ × ℝ // p ∈ cutIntervals s} → {x : ℝ // x ∈ s.erase m} := fun p =>
    have h := mem_cutIntervals.mp p.property
    ⟨p.val.1, Finset.mem_erase.mpr
      ⟨fun he => (not_lt_of_ge (Finset.le_max' s p.val.2 h.2.1)) (he ▸ h.2.2.1),
        h.1⟩⟩
  have hi : Function.Injective f := by
    intro p q he
    have hstart : p.val.1 = q.val.1 := congrArg (fun x : {x : ℝ // x ∈ s.erase m} => x.val) he
    have hp := mem_cutIntervals.mp p.property
    have hq := mem_cutIntervals.mp q.property
    have hfinish : p.val.2 = q.val.2 := by
      rcases lt_trichotomy p.val.2 q.val.2 with hh | hh | hh
      · exact (hq.2.2.2 p.val.2 hp.2.1 ⟨hstart ▸ hp.2.2.1, hh⟩).elim
      · exact hh
      · exact (hp.2.2.2 q.val.2 hq.2.1 ⟨hstart.symm ▸ hq.2.2.1, hh⟩).elim
    exact Subtype.ext (Prod.ext hstart hfinish)
  have hsurj : Function.Surjective f := by
    intro a
    have ha := Finset.mem_erase.mp a.property
    let T := s.filter (fun b => a.val < b)
    have hT : T.Nonempty := ⟨m, Finset.mem_filter.mpr
      ⟨hm, lt_of_le_of_ne (Finset.le_max' s a.val ha.2) ha.1⟩⟩
    let b := T.min' hT
    have hb := Finset.mem_filter.mp (Finset.min'_mem T hT)
    have hcon : ConsecutiveCut s a.val b := by
      refine ⟨ha.2, hb.1, hb.2, ?_⟩
      intro z hz h
      exact (not_lt_of_ge (Finset.min'_le T z (Finset.mem_filter.mpr ⟨hz, h.1⟩))) h.2
    exact ⟨⟨(a.val, b), mem_cutIntervals.mpr hcon⟩, Subtype.ext rfl⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective f ⟨hi, hsurj⟩)
  simp only [Fintype.card_coe, Finset.card_erase_of_mem hm] at hcard
  have hpos := Finset.card_pos.mpr hs
  omega

end CurvedDudeney.Delta
