import RegularJordan.ActualComponent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A finite set of labels for the actual residual components, and exact
accounting of marks with multiplicity. In particular this never sums a
component once per slot, nor assigns a coincident mark independently
for the different local owners at one physical point. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Accounting
open CurvedDudeney RegularPolygonJordan Set Relation Finset Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : Dynamics.System D}

theorem linked_reverse {p q : Pieces d} (h : linked p q) : linked q p := by
  induction h with
  | refl => exact .refl
  | @tail u v _ h ih =>
    obtain ⟨z,hu,hv⟩ := h
    exact (ReflTransGen.single (show (traceSites v ∩ traceSites u).Nonempty from ⟨z,hv,hu⟩)).trans ih

def relation (d : Dynamics.System D) : Setoid (Pieces d) where
  r := linked
  iseqv := ⟨fun _ => .refl, linked_reverse, ReflTransGen.trans⟩

abbrev Component (d : Dynamics.System D) := Quotient (relation d)
def component (q : Pieces d) : Component d := Quotient.mk _ q
noncomputable instance componentFT (d : Dynamics.System D) : Fintype (Component d) := Fintype.ofFinite _

theorem component_eq {p q : Pieces d} : component p=component q ↔ linked p q :=
  ⟨@Quotient.exact _ (relation d) p q,@Quotient.sound _ (relation d) p q⟩

theorem contains_class {p : Pieces d} {v : Bool × Plane} {a : State d}
    (coord : site a=v) : contains p v ↔ component p=component a.slot := by
  constructor
  · rintro ⟨b,hb,hv⟩
    exact component_eq.mpr (extend (a:=b) (c:=a) hb (hv.trans coord.symm))
  · intro eq
    exact ⟨a,component_eq.mp eq,coord⟩

theorem unique_class {v : Bool × Plane} (hv : ∃ a : State d,site a=v) :
    ∃! c : Component d, contains c.out v := by
  obtain ⟨a,h⟩ := hv
  refine ⟨component a.slot,(contains_class h).mpr (Quotient.out_eq _),?_⟩
  intro c hc
  exact (Quotient.out_eq c).symm.trans ((contains_class h).mp hc)

/-- Partition a finite multiset of marked incidences by the true component
of their placed coordinate. Other multiplicities (say two rim resources at
one site) are retained by weights; the coordinate map need not be injective. -/
theorem sum_sites {I M : Type*} [AddCommMonoid M] (points : Finset I)
    (where_ : I → Bool × Plane) (weight : I → M)
    (covers : ∀ i∈points, ∃ a : State d, site a=where_ i) :
    ∑ c : Component d, ∑ i ∈ points.filter (fun i => contains c.out (where_ i)), weight i =
      ∑ i ∈ points, weight i := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨q,hq⟩ := covers i hi
  have h (c : Component d) : contains c.out (where_ i) ↔ c=component q.slot := by
    rw [contains_class hq]
    change Quotient.mk (relation d) c.out = _ ↔ _
    rw [Quotient.out_eq]
  simp [h]

theorem exceptional_seen (v : ↥(Return.exceptional (Dynamics.F d)
    (Dynamics.exterior d) (Dynamics.singular d))) :
    ∃ a : State d, site a = (v.1.1.1,v.1.1.2.2) := by
  obtain ⟨_,h⟩ := charge_in_component d
  obtain ⟨a,_,ha,_⟩ := h v
  exact ⟨a,Prod.ext ha.1 ha.2.2⟩

#print axioms unique_class
#print axioms sum_sites
#print axioms exceptional_seen
end RegularJordan.ActualSlots.Accounting
