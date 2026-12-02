import RandomPascal.ConeProof
import RandomPascal.Conditional

/-! Composition of independently kernel-checked subdivision blocks.
The literal forms and vertices emitted by the external generator are
checked by equality proofs before the blocks can be joined. -/

open scoped BigOperators
open Filter Topology
noncomputable section
namespace RandomPascal

deriving instance DecidableEq for V4
deriving instance DecidableEq for AbsAtom
deriving instance DecidableEq for ConeForm

theorem checkReducedTree_join
    (f g : ConeForm) (v vl vr : IntVertices) (i j : Fin 4)
    (l r : ConeTree)
    (hne : i ≠ j) (hm : intMidOK (v i) (v j) = true)
    (hg : compressForm f v = g)
    (hvl : intChild v i j = vl) (hvr : intChild v j i = vr)
    (hl : checkReducedTree g vl l = true)
    (hr : checkReducedTree g vr r = true) :
    checkReducedTree f v (.split i j l r) = true := by
  simp only [checkReducedTree, hg, hvl, hvr, hl, hr, hm,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hne,rfl⟩,rfl⟩,rfl⟩

/-- Each permutation can have its own tree for each Bernstein coefficient;
the resulting real inequalities are sufficient for the local certificate. -/
theorem localCertificate_of_orderBounds (c : Certificate)
    (h : ∀ o : Equiv.Perm (Fin 4), ∀ x ∈ generatedCone (orderVertices o),
      ∀ k : Fin 4, 0 ≤ (bernsteinForm c (orderBranch o) k).eval x)
    (hd : 0 < c.den) (hi : lowP c < highP c)
    (p : ℝ) (hl : lowP c ≤ p) (hu : p ≤ highP c) : LocalCertificate c p := by
  intro a b d e ha hb hd' he
  let x : R4 := ![a,b,d,e]
  have hx : ∀ i, 0 ≤ x i := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hd'
    · exact he
  obtain ⟨o,ho⟩ := nonnegative_order_cover x hx
  have H := local_of_coneForms c (orderBranch o) x (orderCone_branch o x ho)
    hd hi p hl hu (h o x ho)
  simpa [x,mass4] using H

theorem orderBound_of_chunk (c : Certificate) (o : Equiv.Perm (Fin 4))
    (k : Fin 4) (f : ConeForm) (v : IntVertices) (t : ConeTree)
    (hf : bernsteinForm c (orderBranch o) k = f)
    (hv : rootIntVertices o = v)
    (h : checkReducedTree f v t = true)
    (x : R4) (hx : x ∈ generatedCone (orderVertices o)) :
    0 ≤ (bernsteinForm c (orderBranch o) k).eval x := by
  have hx' := rootInt_cover o x hx
  rw [hv] at hx'
  rw [hf]
  exact checkReducedTree_sound f v t h x hx'

end RandomPascal
