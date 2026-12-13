import Mathlib
import CurvedDudeney.RoundFour

/-!
Finite cut parity and scalar radical elimination for the direct exterior route.
The cut lemma is independent of any surface or metric assumptions. The leaf
property is a property of a chosen side-graph forest, not a geometric supply.
-/
set_option autoImplicit false

namespace CurvedDudeney.Direct.Integration

def crossing (a b : Bool) : Nat := if a = b then 0 else 1

def lastVertex (a : Bool) : List Bool → Bool
  | [] => a
  | b :: bs => lastVertex b bs

def crossingCount (a : Bool) : List Bool → Nat
  | [] => 0
  | b :: bs => crossing a b + crossingCount b bs

/-- The mod-two boundary of a walk depends only on its endpoints. -/
theorem crossing_parity (a : Bool) (xs : List Bool) :
    crossingCount a xs % 2 = crossing a (lastVertex a xs) := by
  induction xs generalizing a with
  | nil => simp [crossingCount, lastVertex, crossing]
  | cons b bs ih =>
    simp only [crossingCount, lastVertex]
    rw [Nat.add_mod, ih b]
    cases h : lastVertex b bs <;> cases a <;> cases b <;> simp [crossing]

theorem closed_walk_even (a : Bool) (xs : List Bool)
    (h : lastVertex a xs = a) : crossingCount a xs % 2 = 0 := by
  rw [crossing_parity, h]
  simp [crossing]

/-- No cut can be supported on a side forest, if every side walk is closed
after identifying its tips. The even-count hypothesis counts occurrences;
for selected non-loop edges it is the same as counting distinct edges.
The forest leaf and occurrence-identification obligations are separate. -/
theorem no_cut_supported_on_forest {E S : Type} [DecidableEq E]
    (selected cut : Finset E) (incident : S → E → Prop)
    [∀ s, DecidablePred (incident s)]
    (sub : cut ⊆ selected)
    (leaf : ∀ f : Finset E, f ⊆ selected → f.Nonempty →
      ∃ s : S, (f.filter (incident s)).card = 1)
    (even : ∀ s : S, (cut.filter (incident s)).card % 2 = 0) :
    cut = ∅ := by
  by_contra ne
  obtain ⟨s, hs⟩ := leaf cut sub (Finset.nonempty_iff_ne_empty.mpr ne)
  have h := even s
  omega

/-- R3: the scalar equation from the (u,v,k) Hermitian minor forces both
rational coefficients to vanish. The input is irrationality, not any
assumption about geometric realizability. -/
theorem radical_scalar (h : ℝ) (irr : ∀ r : ℚ, h ≠ (r : ℝ))
    (p q : ℚ) (eq : (p : ℝ)^2 = h * (q : ℝ)^2) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst q
    have hz : (p : ℝ)^2 = 0 := by simpa using eq
    have hp : (p : ℝ) = 0 := by
      by_contra hn
      exact (pow_ne_zero 2 hn) hz
    exact ⟨by exact_mod_cast hp, rfl⟩
  · exfalso
    apply irr (p^2 / q^2)
    push_cast
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    apply (eq_div_iff (pow_ne_zero 2 hq')).2
    exact eq.symm

/-- The remaining (u,k,k') minor. -/
theorem radical_kernel_pair (h x : ℝ) (hp : 0 < h)
    (eq : -h * x^2 / 2 = 0) : x = 0 := by
  have hz : h * x^2 = 0 := by linarith
  have hx : x^2 = 0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hp)
  by_contra hn
  exact (pow_ne_zero 2 hn) hx

/-- R4 parallel gap consequence after expansion of the ordered skew form.
Positive base and nonnegative intervening lengths rule out equal signs.
The signs are encoded by the order of the two occurrences. -/
theorem parallel_gap (a x y : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (s t : Bool)
    (eq : (if s then a + 2*x else -(a + 2*x)) +
          (if t then a + 2*y else -(a + 2*y)) = 0) :
    s ≠ t ∧ x = y := by
  cases s <;> cases t <;> simp at eq ⊢ <;> linarith

/-- An unoriented multigraph edge crosses a vertex cut. -/
def Crosses {V : Type} [DecidableEq V] (U : Finset V) (e : V × V) : Prop :=
  (e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.2 ∈ U ∧ e.1 ∉ U)

/-- Connectivity expressed by nontrivial cuts, allowing parallel edges and
loops. No matrix rank or simple-graph encoding is needed. -/
def CutConnected {V E : Type} [Fintype V] [DecidableEq V]
    (all : Finset E) (ends : E → V × V) : Prop :=
  ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
    ∃ e ∈ all, Crosses U (ends e)

/-- Delete the edges of a side forest from the endpoint graph (after tip
identification). A separating cut would be supported on that forest. -/
theorem forest_deletion_connected {V E S : Type} [Fintype V]
    [DecidableEq V] [DecidableEq E]
    (all selected : Finset E) (ends : E → V × V)
    (incident : S → E → Prop) [∀ s, DecidablePred (incident s)]
    (connected : CutConnected all ends)
    (leaf : ∀ f : Finset E, f ⊆ selected → f.Nonempty →
      ∃ s : S, (f.filter (incident s)).card = 1)
    (even : ∀ (U : Finset V) (cut : Finset E),
      (∀ e, e ∈ cut ↔ e ∈ all ∧ Crosses U (ends e)) →
      cut ⊆ selected → ∀ s : S, (cut.filter (incident s)).card % 2 = 0) :
    CutConnected (all \ selected) ends := by
  classical
  intro U hn hU
  by_contra noEdge
  let cut := all.filter fun e => Crosses U (ends e)
  have memCut (e : E) : e ∈ cut ↔ e ∈ all ∧ Crosses U (ends e) :=
    Finset.mem_filter
  have sub : cut ⊆ selected := by
    intro e he
    obtain ⟨ha, hc⟩ := (memCut e).mp he
    by_contra hnot
    exact noEdge ⟨e, Finset.mem_sdiff.mpr ⟨ha, hnot⟩, hc⟩
  have hz := no_cut_supported_on_forest selected cut incident sub leaf
    (even U cut memCut sub)
  obtain ⟨e, he, hc⟩ := connected U hn hU
  have hit := (memCut e).mpr ⟨he, hc⟩
  rw [hz] at hit
  simpa using hit

/-- A finite nonempty cut-connected multigraph has at least v-1 edges.
Grow a reached set by one vertex and one fresh edge at each step. -/
theorem connected_card_bound {V E : Type} [Fintype V]
    [DecidableEq V] [DecidableEq E] (all : Finset E)
    (ends : E → V × V) (connected : CutConnected all ends)
    (v : V) : Fintype.card V ≤ all.card + 1 := by
  have aux : ∀ n : ℕ, n < Fintype.card V →
      ∃ (U : Finset V) (T : Finset E), U.card = n+1 ∧ T.card = n ∧
        T ⊆ all ∧ ∀ e ∈ T, (ends e).1 ∈ U ∧ (ends e).2 ∈ U := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨{v}, ∅, by simp, by simp, Finset.empty_subset _, ?_⟩
      simp
    | succ n ih =>
      intro hn
      obtain ⟨U, T, hu, ht, sub, closed⟩ := ih (by omega)
      have ne : U ≠ Finset.univ := by
        intro eq
        rw [eq, Finset.card_univ] at hu
        omega
      have nonempty : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, he, hcross⟩ := connected U nonempty ne
      have fresh : e ∉ T := by
        intro hit
        obtain ⟨h1, h2⟩ := closed e hit
        rcases hcross with h | h
        · exact h.2 h2
        · exact h.2 h1
      have grow (z : V) (hz : z ∉ U)
          (hends : (ends e).1 ∈ insert z U ∧ (ends e).2 ∈ insert z U) :
          ∃ (U' : Finset V) (T' : Finset E),
            U'.card = n.succ+1 ∧ T'.card = n.succ ∧
            T' ⊆ all ∧ ∀ f ∈ T', (ends f).1 ∈ U' ∧ (ends f).2 ∈ U' := by
        refine ⟨insert z U, insert e T, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hz, hu]
        · rw [Finset.card_insert_of_notMem fresh, ht]
        · intro f hf
          rcases Finset.mem_insert.mp hf with rfl | hf
          · exact he
          · exact sub hf
        · intro f hf
          rcases Finset.mem_insert.mp hf with rfl | hf
          · exact hends
          · obtain ⟨h1,h2⟩ := closed f hf
            exact ⟨Finset.mem_insert.mpr (.inr h1), Finset.mem_insert.mpr (.inr h2)⟩
      rcases hcross with h | h
      · exact grow (ends e).2 h.2
          ⟨Finset.mem_insert.mpr (.inr h.1), Finset.mem_insert.mpr (.inl rfl)⟩
      · exact grow (ends e).1 h.2
          ⟨Finset.mem_insert.mpr (.inl rfl), Finset.mem_insert.mpr (.inr h.1)⟩
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨_, T, _, ht, sub, _⟩ :=
    aux (Fintype.card V - 1) (by omega)
  have hc := Finset.card_le_card sub
  omega

/-- Rank-free endpoint incidence inequality. V is the endpoint quotient
after identifying tips of each cap, b is the number of vertex merges.
The side forest contains n-d edges. The only combinatorial inputs beyond
connectivity are forest leaves and cut parity of the actual side walks. -/
theorem endpoint_incidence_bound {V E S : Type} [Fintype V]
    [DecidableEq V] [DecidableEq E] (all selected : Finset E)
    (ends : E → V × V) (incident : S → E → Prop)
    [∀ s, DecidablePred (incident s)]
    (v : V) (connected : CutConnected all ends) (subset : selected ⊆ all)
    (leaf : ∀ f : Finset E, f ⊆ selected → f.Nonempty →
      ∃ s : S, (f.filter (incident s)).card = 1)
    (even : ∀ (U : Finset V) (cut : Finset E),
      (∀ e, e ∈ cut ↔ e ∈ all ∧ Crosses U (ends e)) →
      cut ⊆ selected → ∀ s : S, (cut.filter (incident s)).card % 2 = 0)
    (n d c b : ℕ) (forestSize : selected.card + d = n)
    (vertexSize : Fintype.card V + b = c) :
    n + c ≤ all.card + d + b + 1 := by
  have conn := forest_deletion_connected all selected ends incident connected leaf even
  have h := connected_card_bound (all \ selected) ends conn v
  have ds := Finset.card_sdiff_of_subset subset
  have le := Finset.card_le_card subset
  omega

/-- The direct route needs only the three-piece contradiction at its final
interface. The existing small-piece, four-piece and scale theorems are reused.
This theorem does not supply the three-piece contradiction. -/
theorem minimum_of_three (exclude : Three → False) : MinimumFour := by
  refine ⟨Eta.upper, ?_⟩
  intro k hk hd
  by_cases hs : k < 3
  · exact Alpha.smallExclusion k hs hd
  · have he : k = 3 := by omega
    subst k
    obtain ⟨D⟩ := (dissection_iff triangle (square equalAreaSide) 3).mp hd
    exact exclude D

theorem arbitrary_minimum_of_three (exclude : Three → False) :
    ArbitraryScaleMinimumFour :=
  assemble_arbitrary (minimum_of_three exclude) Eta.smallScaleRigidity

end CurvedDudeney.Direct.Integration
