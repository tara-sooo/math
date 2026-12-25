import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Bridge cuts for finite incidence multigraphs at Euler characteristic one

Bands are individually labeled. Loops and repeated endpoint pairs are not
excluded by the definition. Their impossibility, when the edge budget is
exactly one less than the number of vertices, is a consequence, not an input.
-/
namespace CurvedJ3.RibbonIncidence
open SimpleGraph
variable {B V : Type*}

def graph (l r : B → V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Set.range (fun b => s(l b,r b)))

lemma end_reachable (l r : B → V) (b : B) : (graph l r).Reachable (l b) (r b) := by
  by_cases h : l b = r b
  · rw [h]
  · apply SimpleGraph.Adj.reachable; exact (fromEdgeSet_adj _).mpr ⟨⟨b,rfl⟩,h⟩

lemma propagate {l r : B → V} {T : V → V → Prop} (rel : Equivalence T)
    (bands : ∀ b, T (l b) (r b)) {x y} (path : (graph l r).Reachable x y) : T x y := by
  obtain ⟨w⟩ := path
  induction w with
  | nil => exact rel.refl _
  | cons a _ ih =>
    obtain ⟨b,he⟩ := ((fromEdgeSet_adj _).mp a).1
    rcases Sym2.eq_iff.mp he with ⟨e,f⟩|⟨e,f⟩
    · exact rel.trans (e ▸ f ▸ bands b) ih
    · exact rel.trans (e ▸ f ▸ rel.symm (bands b)) ih

lemma edge_card_le [Finite B] [Finite V] (l r : B → V) :
    Nat.card (graph l r).edgeSet ≤ Nat.card B := by
  let a : B → Sym2 V := fun b => s(l b,r b)
  have sub : (graph l r).edgeSet ⊆ Set.range a := by
    rw [graph,edgeSet_fromEdgeSet]; exact Set.sdiff_subset
  have h := Nat.card_le_card_of_injective (Set.inclusion sub) (Set.inclusion_injective sub)
  exact h.trans (Nat.card_le_card_of_surjective (Set.rangeFactorization a) (Set.rangeFactorization_surjective (f:=a)))

/-- Deleting a *physical labeled band* in a minimal connected finite
incidence diagram disconnects its two ends, including for a multigraph. -/
theorem cuts_of_euler [Finite B] [Finite V] (l r : B → V)
    (conn : (graph l r).Connected) (euler : Nat.card B+1=Nat.card V) (b : B) :
    ∃ S : V → Bool, S (l b) ≠ S (r b) ∧ ∀ a ≠ b, S (l a) = S (r a) := by
  classical
  let U := {a : B // a≠b}
  let L (a : U) := l a.1
  let R (a : U) := r a.1
  let G := graph L R
  have other (a : B) (h : a ≠ b) : G.Reachable (l a) (r a) := end_reachable L R ⟨a,h⟩
  have gap : ¬G.Reachable (l b) (r b) := by
    intro bypass
    have all (a : B) : G.Reachable (l a) (r a) := by
      by_cases h : a=b
      · simpa [h] using bypass
      · exact other a h
    letI : Nonempty V := conn.nonempty
    have hc : G.Connected := ⟨fun v w => propagate G.reachable_is_equivalence all (conn v w)⟩
    have low := hc.card_vert_le_card_edgeSet_add_one
    have high := edge_card_le L R
    have lt : Nat.card U < Nat.card B := by
      letI := Fintype.ofFinite B
      simp only [U,Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_lt (x:=b) (by simp)
    change Nat.card G.edgeSet ≤ Nat.card U at high
    omega
  refine ⟨fun v => decide (G.Reachable (l b) v),?_,?_⟩
  · simp [gap]
  · intro a h
    have e := other a h
    have : G.Reachable (l b) (l a) ↔ G.Reachable (l b) (r a) :=
      ⟨fun f => f.trans e,fun f => f.trans e.symm⟩
    simp only [this]

end CurvedJ3.RibbonIncidence
