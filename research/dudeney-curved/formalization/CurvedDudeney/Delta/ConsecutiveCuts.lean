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
    ⟨p.val.1, Finset.mem_erase.mpr ⟨by
      intro he
      have hle : p.val.2 ≤ m := Finset.le_max' s p.val.2 h.2.1
      rw [← he] at hle
      exact (not_lt_of_ge hle) h.2.2.1, h.1⟩⟩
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

/-- Marking k distinct points strictly inside an actual arc creates
exactly k+1 consecutive parameter intervals. -/
theorem marked_arc_interval_count (a : Arc) (cuts : Finset Plane)
    (hc : ∀ x ∈ cuts, x ∈ Beta.arcOpen a) :
    let s := (arcCutParameters_finite a (↑cuts : Set Plane) cuts.finite_toSet).toFinset
    (cutIntervals s).card = cuts.card + 1 := by
  classical
  let s := (arcCutParameters_finite a (↑cuts : Set Plane) cuts.finite_toSet).toFinset
  let ends : Finset ℝ := {0, 1}
  let middle := s \ ends
  have hends : ends ⊆ s := by
    intro x hx
    have hu : x ∈ ({0, 1} : Set ℝ) := by simpa [ends] using hx
    exact (Set.Finite.mem_toFinset _).mpr (Or.inl hu)
  have ht (t : middle) : ∃ u : ArcParameter, u.val = t.val ∧ a.point u ∈ cuts := by
    obtain ⟨hs, hne⟩ := Finset.mem_sdiff.mp t.property
    have ht' := (Set.Finite.mem_toFinset _).mp hs
    rcases ht' with he | he
    · have hmem : t.val ∈ ends := by simpa [ends] using he
      exact (hne hmem).elim
    · exact he
  choose param hparam hcut using ht
  let f : middle → cuts := fun t => ⟨a.point (param t), hcut t⟩
  have hi : Function.Injective f := by
    intro t u he
    have hp : param t = param u :=
      a.injective (congrArg (fun x : cuts => x.val) he)
    exact Subtype.ext ((hparam t).symm.trans ((congrArg Subtype.val hp).trans (hparam u)))
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨u, hu⟩ := (hc x.val x.property).1
    have hs : u.val ∈ s := (Set.Finite.mem_toFinset _).mpr (Or.inr ⟨u, rfl, hu.symm ▸ x.property⟩)
    have hn : u.val ∉ ends := by
      intro he
      have hn' := (hc x.val x.property).2
      apply hn'
      have hval : u.val = 0 ∨ u.val = 1 := by simpa [ends] using he
      rcases hval with h0 | h1
      · have hpar : u = paramZero := Subtype.ext h0
        exact Or.inl (hu.symm.trans (congrArg a.point hpar))
      · have hpar : u = paramOne := Subtype.ext h1
        exact Or.inr (show x.val ∈ ({a.finish} : Set Plane) from
          hu.symm.trans (congrArg a.point hpar))
    let t : middle := ⟨u.val, Finset.mem_sdiff.mpr ⟨hs, hn⟩⟩
    have hpar : param t = u := Subtype.ext (hparam t)
    exact ⟨t, Subtype.ext ((congrArg a.point hpar).trans hu)⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective f ⟨hi, hsurj⟩)
  simp only [Fintype.card_coe] at hcard
  have hparts := Finset.card_sdiff_add_card_eq_card hends
  have hEndCard : ends.card = 2 := by simp [ends]
  have hnonempty : s.Nonempty := ⟨0, hends (by simp [ends])⟩
  have hIntervals := cutIntervals_card_add_one s hnonempty
  change (cutIntervals s).card = cuts.card + 1
  change middle.card = cuts.card at hcard
  change middle.card + ends.card = s.card at hparts
  rw [hcard, hEndCard] at hparts
  omega

end CurvedDudeney.Delta
