import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Group

/-! A spanning gauge for an arbitrary *named* finite multigraph. Parallel
edges remain distinct. The residual incidence graph has one vertex per
horizontal level component and one edge per rectangle or whole cylinder.
No surface classification or orientation hypothesis is used. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.Incidence
variable {V E : Type*}

inductive Walk (s t : E → V) : V → V → Type _
  | nil (v : V) : Walk s t v v
  | forward {v : V} (e : E) (p : Walk s t v (s e)) : Walk s t v (t e)
  | back {v : V} (e : E) (p : Walk s t v (t e)) : Walk s t v (s e)

variable {s t : E → V}

def Walk.length {v w : V} : Walk s t v w → ℕ
  | .nil _ => 0
  | .forward _ p => p.length+1
  | .back _ p => p.length+1

def depth (s t : E → V) (r v : V) : ℕ :=
  sInf (Set.range (@Walk.length V E s t r v))

theorem depth_le {r v : V} (p : Walk s t r v) : depth s t r v ≤ p.length :=
  Nat.sInf_le ⟨p,rfl⟩

structure Parent (s t : E → V) (d : V → ℕ) (v : V) where
  edge : E
  forward : Bool
  child : (if forward then t edge else s edge) = v
  down : d (if forward then s edge else t edge) < d v

theorem exists_parent {r v : V} (h : Nonempty (Walk s t r v)) (hv : v≠r) :
    Nonempty (Parent s t (depth s t r) v) := by
  obtain ⟨p,hp⟩ : ∃ p : Walk s t r v, p.length=depth s t r v :=
    Nat.sInf_mem (Set.range_nonempty_iff_nonempty.mpr h)
  cases p with
  | nil => exact (hv rfl).elim
  | forward e p =>
    refine ⟨⟨e,true,rfl,?_⟩⟩
    change depth s t r (s e) < depth s t r (t e)
    exact (depth_le p).trans_lt (hp ▸ Nat.lt_succ_self p.length)
  | back e p =>
    refine ⟨⟨e,false,rfl,?_⟩⟩
    change depth s t r (t e) < depth s t r (s e)
    exact (depth_le p).trans_lt (hp ▸ Nat.lt_succ_self p.length)

variable {d : V → ℕ} {r : V} (P : (v : V) → v ≠ r → Parent s t d v)

/-- The chosen predecessor edges are all distinct, even in a multigraph. -/
theorem parent_injective :
    Function.Injective (fun v : {v : V // v ≠ r} => (P v v.2).edge) := by
  intro a b he
  have ha := (P a a.2).child
  have hb := (P b b.2).child
  have da := (P a a.2).down
  have db := (P b b.2).down
  change (P a a.2).edge = (P b b.2).edge at he
  rw [he] at ha da
  apply Subtype.ext
  cases ea : (P a a.2).forward <;> cases eb : (P b b.2).forward <;>
    simp only [ea,eb,Bool.false_eq_true,↓reduceIte] at ha hb da db <;>
    first | exact ha.symm.trans hb | (rw [hb] at da; rw [ha] at db; omega)

def treeEdges [Fintype V] [DecidableEq V] [DecidableEq E] : Finset E :=
  Finset.univ.image (fun v : {v : V // v ≠ r} => (P v v.2).edge)

theorem leftover_le_one [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (h : Fintype.card E ≤ Fintype.card V) :
    (Finset.univ \ treeEdges P).card ≤ 1 := by
  have ht : (treeEdges P).card = Fintype.card {v : V // v≠r} := by
    unfold treeEdges
    rw [Finset.card_image_of_injective _ (parent_injective P), Finset.card_univ]
  have hcard : Fintype.card {v : V // v≠r} = Fintype.card V-1 := by
    simp [Fintype.card_subtype_compl]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,ht,hcard]
  omega

variable {H : Type*} [Group H] [DecidableEq V]
/-- Actual transport from the chosen root, via the predecessor edges. -/
def frame (f : E → H) (v : V) : H :=
  if h : v = r then 1 else
    let p := P v h
    (if p.forward then f p.edge else (f p.edge)⁻¹) *
      frame f (if p.forward then s p.edge else t p.edge)
termination_by d v
decreasing_by exact (P v h).down

/-- The normalized motion of every selected tree edge is the identity. -/
theorem parent_gauge (f : E → H) (v : V) (hv : v≠r) :
    let e := (P v hv).edge
    (frame P f (t e))⁻¹ * f e * frame P f (s e) = 1 := by
  let p := P v hv
  have hF : frame P f v = (if p.forward then f p.edge else (f p.edge)⁻¹) *
      frame P f (if p.forward then s p.edge else t p.edge) := by
    rw [frame, dif_neg hv]
  have hc := p.child
  change (frame P f (t p.edge))⁻¹ * f p.edge * frame P f (s p.edge) = 1
  cases hb : p.forward <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hc hF
  · rw [hc,hF]
    group
  · rw [hc,hF]
    group

#print axioms exists_parent
#print axioms leftover_le_one
#print axioms parent_gauge
end RegularJordan.Incidence
