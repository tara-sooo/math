import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Sets.Closeds
import Mathlib.Tactic.Linarith

/-! # Reserve the collar balls *before* selecting exterior guards

The new drawing is required to respect open edge tubes only. We first
deduce a positive closed ball for each previously chosen frozen-edge
interior point, then exclude that ball from every other edge tube. All
old edges still lie in their respective tubes. Consequently the whole
old and new graphs agree in the prescribed smaller balls; an exterior
witness picked there before the redrawing cannot escape the certificate
through a subsequent unknown radius reduction.
-/
noncomputable section
open Set Metric
namespace CurvedJ3.PolyReplace

theorem reserve_frozen_collar_balls {X E I : Type*} [PseudoMetricSpace X] [Finite E] [Finite I]
    (A : E→Set X) (hA : ∀ e,IsClosed (A e)) (x : I→X) (edge : I→E) (cap : I→ℝ)
    (hcap : ∀ i,0<cap i) (hexcl : ∀ i e,e≠edge i → x i∉A e) :
    ∃ r : I→ℝ, ∃ U : E→Set X, (∀ i,0<r i ∧ r i≤cap i) ∧ (∀ e,IsOpen (U e) ∧ A e⊆U e) ∧
    ∀ B : E→Set X,(∀ e,B e⊆U e) → (∀ i,B (edge i)=A (edge i)) →
    ∀ i y,y∈closedBall (x i) (r i) → (y∈⋃ e,B e ↔ y∈A (edge i)) ∧
      (y∈⋃ e,A e ↔ y∈A (edge i)) := by
  classical
  let other (i : I) := ⋃ e : {e : E // e≠edge i}, A e.val
  have ho (i : I) : IsOpen (other i)ᶜ := (isClosed_iUnion_of_finite fun e : {e : E // e≠edge i} => hA e.val).isOpen_compl
  have hx (i : I) : x i∈(other i)ᶜ := by
    intro hm
    obtain ⟨e,he⟩ := mem_iUnion.mp hm
    exact hexcl _ _ e.property he
  choose s hs hsB using fun i => Metric.isOpen_iff.mp (ho i) (x i) (hx i)
  let r i := min (cap i) (s i/2)
  have hr i : 0<r i := lt_min (hcap i) (half_pos (hs i))
  have havoid (i : I) {e : E} (he : e≠edge i) {y : X} (hy : y∈closedBall (x i) (r i)) : y∉A e := by
    have hs' : r i<s i := lt_of_le_of_lt (min_le_right _ _) (half_lt_self (hs i))
    exact fun hm => hsB i (lt_of_le_of_lt (mem_closedBall.mp hy) hs') (mem_iUnion.mpr ⟨⟨e,he⟩,hm⟩)
  let U (e : E) := ⋂ i : {i : I // e≠edge i}, (closedBall (x i.val) (r i.val))ᶜ
  have hU (e : E) : IsOpen (U e) ∧ A e⊆U e := by
    refine ⟨isOpen_iInter_of_finite (fun _ => isClosed_closedBall.isOpen_compl),?_⟩
    intro y hy
    exact mem_iInter.mpr fun i hb => havoid i.val i.property hb hy
  refine ⟨r,U,fun i => ⟨hr i,min_le_left _ _⟩,hU,?_⟩
  intro B hB hf i y hy
  constructor
  · constructor
    · intro hm
      obtain ⟨e,he⟩ := mem_iUnion.mp hm
      by_cases hi : e=edge i
      · exact hf i ▸ (hi ▸ he : y∈B (edge i))
      · exact (mem_iInter.mp (hB e he) ⟨i,hi⟩ hy).elim
    · exact fun hm => mem_iUnion.mpr ⟨edge i,(hf i).symm ▸ hm⟩
  · constructor
    · intro hm
      obtain ⟨e,he⟩ := mem_iUnion.mp hm
      by_cases hi : e=edge i
      · exact hi ▸ he
      · exact (havoid i hi hy he).elim
    · exact fun hm => mem_iUnion.mpr ⟨edge i,hm⟩

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.reserve_frozen_collar_balls
