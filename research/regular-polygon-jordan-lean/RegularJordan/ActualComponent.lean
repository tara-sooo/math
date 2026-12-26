import RegularJordan.ActualCharge

/-! # Residual components and their local exceptional cuts

The two ends of a single slot belong to the same rectangle or annulus.
Distinct slots are incident precisely when their actual placements meet
at a point on the same level. This connectivity is coarser than a legal
point trajectory, as required for the component count.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots
open RegularPolygonJordan CurvedDudeney Set Relation
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : Dynamics.System D}

def traceSites (p : Pieces d) : Set (Bool × Plane) :=
  {x | ∃ a : State d, a.slot = p ∧ site a = x}

abbrev linked (p q : Pieces d) := ClosedIncidence.reach traceSites p q

theorem extend {p : Pieces d} {a c : State d} (h : linked p a.slot)
    (eq : site a = site c) : linked p c.slot :=
  .tail h ⟨site a,⟨a,rfl,rfl⟩,⟨c,rfl,eq.symm⟩⟩

theorem walk_stays {p : Pieces d} {a c : State d}
    (h : linked p a.slot) (path : ReflTransGen (Move d) a c) : linked p c.slot := by
  induction path with
  | refl => exact h
  | tail _ step ih =>
    cases step with
    | @contact a c ht hx => exact extend (a := a) (c := c) ih (Prod.ext ht hx)
    | forward => exact ih
    | back => exact ih

def contains (p : Pieces d) (v : Bool × Plane) : Prop :=
  ∃ a : State d, linked p a.slot ∧ site a = v

abbrev Cuts (p : Pieces d) := {z : ↥(Return.exceptional (Dynamics.F d)
    (Dynamics.exterior d) (Dynamics.singular d)) // contains p (z.1.1.1,z.1.1.2.2)}
abbrev InnerSites (p : Pieces d) := {z : Dynamics.TaggedInterior d // contains p z.1}

theorem local_injection (p : Pieces d) : Nonempty (Cuts p ↪ InnerSites p) := by
  obtain ⟨g,hg⟩ := charge_in_component d
  have localizes (s : Cuts p) : contains p (g s.1).1 := by
    obtain ⟨a,b,ha,hb,path,_⟩ := hg s.1
    obtain ⟨c,hc,he⟩ := s.2
    have eq : site a = (s.1.1.1.1,s.1.1.1.2.2) := Prod.ext ha.1 ha.2.2
    exact ⟨b,walk_stays (extend (a := c) (c := a) hc (he.trans eq.symm)) path,hb⟩
  exact ⟨⟨fun s => ⟨g s.1,localizes s⟩,fun u v he =>
    Subtype.ext (g.injective (congrArg Subtype.val he))⟩⟩

theorem local_bound (p : Pieces d) : Nat.card (Cuts p) ≤ Nat.card (InnerSites p) := by
  obtain ⟨f⟩ := local_injection p
  exact Nat.card_le_card_of_injective _ f.injective

#print axioms local_injection
#print axioms local_bound
end RegularJordan.ActualSlots
