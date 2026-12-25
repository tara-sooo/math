import Mathlib.Topology.Connected.Clopen
import Mathlib.Logic.Relation

/-! Turn intersections of finite *closed physical carriers* into the
actual components of their union. This applies to the level arcs and
isolated vertices; no local tangent or CW decomposition is required. -/
set_option autoImplicit false
namespace RegularJordan.ClosedIncidence
open Set Relation
variable {I X : Type*}
def reach (A : I → Set X) : I → I → Prop :=
  ReflTransGen fun i j => (A i ∩ A j).Nonempty

def region (A : I → Set X) (i : I) : Set X :=
  ⋃ j : {j : I // reach A i j}, A j.1

theorem mem_region {A : I → Set X} {i : I} {x : X} :
    x ∈ region A i ↔ ∃ j, reach A i j ∧ x∈A j := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact ⟨j.1,j.2,hj⟩
  · rintro ⟨j,h,hj⟩
    exact mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩

theorem subset_region (A : I → Set X) (i : I) : A i ⊆ region A i :=
  fun _ hx => mem_region.mpr ⟨i,.refl,hx⟩

variable [TopologicalSpace X]

theorem closed_region [Finite I] {A : I → Set X} (h : ∀ i,IsClosed (A i)) (i : I) :
    IsClosed (region A i) := isClosed_iUnion_of_finite fun j => h j.1

theorem real_component [Finite I] (A : I → Set X) (closed : ∀ j,IsClosed (A j))
    (pc : ∀ j,IsPreconnected (A j)) (i : I) {x : X} (hx : x∈A i) :
    connectedComponentIn (⋃ j,A j) x=region A i := by
  classical
  let U := ⋃ j,A j
  let N := ⋃ j : {j : I // ¬reach A i j}, A j.1
  have union : U ⊆ region A i ∪ N := by
    rintro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    by_cases hr : reach A i j
    · exact Or.inl (mem_region.mpr ⟨j,hr,hj⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,hr⟩,hj⟩)
  have dis : Disjoint (region A i) N := by
    apply disjoint_left.mpr
    intro y h₁ h₂
    obtain ⟨j,hj,hy⟩ := mem_region.mp h₁
    obtain ⟨k,hk⟩ := mem_iUnion.mp h₂
    exact k.2 (hj.tail ⟨y,hy,hk⟩)
  have ht : IsClosed N := isClosed_iUnion_of_finite fun j => closed j.1
  have cx : x ∈ connectedComponentIn U x := mem_connectedComponentIn (mem_iUnion.mpr ⟨i,hx⟩)
  have only := (isPreconnected_iff_subset_of_disjoint_closed.mp
    (isPreconnected_connectedComponentIn (F:=U) (x:=x))) _ _ (closed_region closed i) ht
    ((connectedComponentIn_subset U x).trans union) (by rw [dis.inter_eq,inter_empty])
  refine subset_antisymm (only.resolve_right (fun hh => disjoint_left.mp dis (subset_region A i hx) (hh cx))) ?_
  have sub {j : I} (h : reach A i j) : A j ⊆ connectedComponentIn U x := by
    induction h with
    | refl => exact (pc i).subset_connectedComponentIn hx (subset_iUnion A i)
    | @tail b c h step ih =>
      obtain ⟨z,hb,hc⟩ := step
      rw [connectedComponentIn_eq (ih hb)]
      exact (pc c).subset_connectedComponentIn hc (subset_iUnion A c)
  intro y hy
  obtain ⟨j,hj,hy⟩ := mem_region.mp hy
  exact sub hj hy

/-- When an actual horizontal slot lies in the remaining skeleton,
its two endpoints label the same extracted component. -/
theorem slot_reach [Finite I] (A : I → Set X) (closed : ∀ j,IsClosed (A j))
    (pc : ∀ j,IsPreconnected (A j)) {S : Set X} (hs : IsPreconnected S)
    (sub : S ⊆ ⋃ j,A j) {i j : I} {x y : X} (xi : x∈A i) (xS : x∈S)
    (yj : y∈A j) (yS : y∈S) : reach A i j := by
  have h := hs.subset_connectedComponentIn xS sub yS
  rw [real_component A closed pc i xi] at h
  obtain ⟨k,hk,hy⟩ := mem_region.mp h
  exact hk.tail ⟨y,hy,yj⟩

#print axioms real_component
#print axioms slot_reach
end RegularJordan.ClosedIncidence
