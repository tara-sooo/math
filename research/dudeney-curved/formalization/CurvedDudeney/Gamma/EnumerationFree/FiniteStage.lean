import CurvedDudeney.RoundFive

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Gamma
open EnumerationFree
open scoped BigOperators Classical

section PathTransport

variable {D : Three} {G : RetainedDiagram D} {O : Overlap G}

/-- Congruence transports an actual endpoint, with the inverse motion
in the target-to-source direction. -/
theorem congruent_vertex_transport (e : Occurrence G) (b : Bool) :
    (if e.1 = .source then D.motion (G.owner e.2)
      else (D.motion (G.owner e.2)).symm)
        (G.placedVertex e.1 e.2 b) =
      G.placedVertex (congruent e).1 (congruent e).2 b := by
  rcases e with ⟨c,i⟩
  cases c
  · change D.motion (G.owner i) (G.placedVertex .source i b) =
      G.placedVertex .target i b
    rw [(G.coordinates i b).1, (G.coordinates i b).2]
  · change (D.motion (G.owner i)).symm (G.placedVertex .target i b) =
      G.placedVertex .source i b
    rw [(G.coordinates i b).1, (G.coordinates i b).2]
    exact (D.motion (G.owner i)).symm_apply_apply _

/-- Every prefix of the same alternating path transports both actual
endpoint flags. No straightness or length approximation is needed. -/
theorem pathMotion_vertex (P : EdgePath O) (n : ℕ) (hn : n ≤ P.length)
    (b : Bool) :
    pathMotion P n (G.placedVertex (P.edge 0).1 (P.edge 0).2 b) =
      G.placedVertex (P.edge n).1 (P.edge n).2 (P.bit n b) := by
  induction n with
  | zero =>
    rw [P.initialBit]
    rfl
  | succ n ih =>
    have hlt : n < P.length := by omega
    have hprev := ih (by omega)
    have he := P.step n hlt
    have hb := P.bitStep n b hlt
    by_cases h : n % 2 = 0
    · rw [he,hb,if_pos h,if_pos h]
      simp only [pathMotion, if_pos h, IsometryEquiv.trans_apply, hprev]
      exact congruent_vertex_transport (P.edge n) (P.bit n b)
    · rw [he,hb,if_neg h,if_neg h]
      rw [pathMotion,if_neg h,hprev]
      have hn0 : 0 < n := by omega
      exact O.coords (P.edge n) (P.bit n b) (P.interiorNotLeaf n hn0 hlt)

/-- The two lifted slots remain complementary throughout the path. -/
theorem path_bit_complement (P : EdgePath O) (n : ℕ) (hn : n ≤ P.length)
    (b : Bool) : P.bit n (!b) = !(P.bit n b) := by
  induction n with
  | zero => simp only [P.initialBit]
  | succ n ih =>
    have hlt : n < P.length := by omega
    have hp := ih (by omega)
    rw [P.bitStep n (!b) hlt,P.bitStep n b hlt]
    by_cases h : n % 2 = 0
    · simp only [if_pos h,hp]
    · simp only [if_neg h,hp]
      cases O.flip (P.edge n) <;> cases P.bit n b <;> rfl

/-- Chord length is invariant under the full actual alternating path,
even when a synchronized arc is curved. -/
theorem path_chord_length (P : EdgePath O) (n : ℕ) (hn : n ≤ P.length) :
    dist (G.placedVertex (P.edge n).1 (P.edge n).2 false)
      (G.placedVertex (P.edge n).1 (P.edge n).2 true) =
    dist (G.placedVertex (P.edge 0).1 (P.edge 0).2 false)
      (G.placedVertex (P.edge 0).1 (P.edge 0).2 true) := by
  have h0 := pathMotion_vertex P n hn false
  have h1 := pathMotion_vertex P n hn true
  have hc := path_bit_complement P n hn false
  change P.bit n true = !(P.bit n false) at hc
  rw [hc] at h1
  have hd := (pathMotion P n).isometry.dist_eq
    (G.placedVertex (P.edge 0).1 (P.edge 0).2 false)
    (G.placedVertex (P.edge 0).1 (P.edge 0).2 true)
  rw [h0,h1] at hd
  cases h : P.bit n false
  · simpa [h] using hd
  · simpa [h,dist_comm] using hd

end PathTransport

section CornerArithmetic
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E}

/-- Integral congruence from the actual component charge. This uses the
edge-count multiplicity of the shared graph, not a candidate model. -/
theorem corner_tip_congruence (B : CornerBalances C) (q : Fin C.count) :
    C.t q % 3 = 0 ∧ C.s q % 2 = 0 := by
  have hr : 4*(C.t q : ℝ)+6*(C.FT q : ℝ)+
      6*(C.branches q .source : ℝ)+6*(C.KS q : ℝ) =
      3*(C.s q : ℝ)+6*(C.FS q : ℝ)+6*(C.sigma q : ℝ)+
      6*(C.branches q .target : ℝ)+6*(C.KT q : ℝ) := by
    linarith only [B.charge q]
  have hn : 4*C.t q+6*C.FT q+6*C.branches q .source+6*C.KS q =
      3*C.s q+6*C.FS q+6*C.sigma q+6*C.branches q .target+6*C.KT q := by
    exact_mod_cast hr
  omega

/-- Integral leaf equation, retaining splitCount tips and both cut colors. -/
theorem corner_leaf_nat (B : CornerBalances C) (q : Fin C.count) :
    C.branches q .source+C.branches q .target+C.sigma q+2 =
      C.t q+C.s q+C.KT q+C.KS q+2*C.rank q := by
  have h : (C.branches q .source : ℝ)+(C.branches q .target : ℝ)+
      (C.sigma q : ℝ)+2 =
      (C.t q : ℝ)+(C.s q : ℝ)+(C.KT q : ℝ)+(C.KS q : ℝ)+2*(C.rank q : ℝ) := by
    linarith only [B.leaf q]
  exact_mod_cast h

/-- The seven-pair count already limits splitCount square tips to one.
The extra branch/cut capacity proof below is what removes that one. -/
theorem seven_count_balance (B : ExteriorBudget E) (hm : E.m=7) :
    E.splitS ≤ 1 ∧ E.added.card+1=8-(E.jT+E.jS)+E.splitS := by
  have hc := B.count
  have he := B.countEquation
  have hk := B.cutBudget
  omega

/-- Generic capacity lemma for a connected degree-1--3 component
with three distinguished leaves. Split-tip and added-cut counts are
kept separate; the equality is the integral leaf identity. -/
theorem three_tip_capacity (b s splitCount k rank : ℕ)
    (hs : splitCount ≤ s) (h : b+splitCount+2=3+s+k+2*rank) :
    1+k+2*rank ≤ b := by omega

/-- If the only available branch is in the three-tip tree, a single
added leaf there is impossible. This is the splitCount-tip case of §7.2. -/
theorem seven_split_impossible (budget splitCount k b s localSplit localK : ℕ)
    (hd : budget ≤ 3) (hk : k ≤ budget) (hcount : k+1=budget+splitCount)
    (hpass : 2 ≤ k → splitCount=0)
    (hb : b ≤ budget) (hs : localSplit ≤ s)
    (hleaf : b+localSplit+2=3+s+localK)
    (hconnected : budget=1 → k ≤ localK) : splitCount=0 := by
  by_contra h
  have hk2 : k<2 := by
    by_contra hn
    exact h (hpass (by omega))
  have hbpos : 1 ≤ b := by omega
  have hD : budget=1 := by omega
  have hl := hconnected hD
  omega

/-- If a three-tip tree also contains two unsplit square tips, it
uses the entire three-branch budget and has no capacity for an added cut. -/
theorem three_tip_tree_exhausts (budget k b s localK : ℕ)
    (hd : budget ≤ 3) (hb : b ≤ budget) (hs : 2 ≤ s)
    (hleaf : b+2=3+s+localK) (hk : k+1=budget) :
    budget=3 ∧ b=3 ∧ s=2 ∧ localK=0 ∧ k=2 := by omega

/-- A unicyclic component with two unsplit square tips needs at least
two branches; together with the source-tip tree it exhausts the budget. -/
theorem cycle_tip_exhausts (budget k treeBranches cycleBranches treeTips cycleTips treeCuts cycleCuts : ℕ)
    (hd : budget ≤ 3) (hb : treeBranches+cycleBranches ≤ budget) (hs : 2 ≤ cycleTips)
    (hy : treeBranches+2=3+treeTips+treeCuts)
    (hc : cycleBranches+2=cycleTips+cycleCuts+2) (hk : k+1=budget) :
    budget=3 ∧ treeBranches=1 ∧ cycleBranches=2 ∧ treeTips=0 ∧
      cycleTips=2 ∧ treeCuts=0 ∧ cycleCuts=0 ∧ k=2 := by omega

end CornerArithmetic
end CurvedDudeney.Gamma
