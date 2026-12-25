import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A point of a three-piece physical skeleton has at most four incident
faces. No local link may contain a one-face component (two distinct faces
meet along every arm). Only the four-face case needs a three-face path,
which the actual first crosscut supplies. -/
namespace CurvedJ3.StarConnected

/-- In sizes two and three a spanning link follows from thickness alone;
in size four it suffices that some three distinct faces are in one class.
No connected-link assumption is part of this finite theorem. -/
theorem all_related {A : Type*} [Fintype A] (R : Setoid A)
    (thick : ∀ a, ∃ b, a≠b ∧ R.r a b) (size : Fintype.card A ≤ 4)
    (four : Fintype.card A=4 → ∃ a b c : A,
        a≠b ∧ a≠c ∧ b≠c ∧ R.r a b ∧ R.r a c) (u v : A) : R.r u v := by
  classical
  let C (a : A) := Finset.univ.filter (R.r a)
  let N (a : A) := Finset.univ.filter (fun z => ¬R.r a z)
  have split (a : A) : (C a).card+(N a).card=Fintype.card A := by
    simpa only [C,N,Finset.card_univ] using Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=R.r a)
  have min2 (a : A) : 2≤(C a).card := by
    obtain ⟨b,ne,ab⟩ := thick a
    exact Finset.one_lt_card.mpr ⟨a,by simp [C,R.iseqv.refl a],b,by simp [C,ab],ne⟩
  have none (a : A) (h : Fintype.card A < (C a).card+2) (y : A) : R.r a y := by
    by_contra no
    obtain ⟨z,ne,yz⟩ := thick y
    have az : ¬R.r a z := fun t => no (R.iseqv.trans t (R.iseqv.symm yz))
    have two : 2≤(N a).card := Finset.one_lt_card.mpr ⟨y,by simp [N,no],z,by simp [N,az],ne⟩
    have := split a
    omega
  by_cases eq : Fintype.card A=4
  · obtain ⟨a,b,c,ab,ac,bc,hb,hc⟩ := four eq
    have sub : ({a,b,c} : Finset A)⊆C a := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
      rcases hx with rfl|rfl|rfl
      · exact R.iseqv.refl _
      · exact hb
      · exact hc
    have h3 := Finset.card_le_card sub
    simp [ab,ac,bc] at h3
    have all := none a (by omega)
    exact R.iseqv.trans (R.iseqv.symm (all u)) (all v)
  · exact none u (by have := min2 u; omega) v

end CurvedJ3.StarConnected
