import RegularJordan.ActualHorizontalSides
import RegularJordan.ActualCapRim
import RegularJordan.UncutCircle
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

-- Section: ActualHorizontalBoundaryLabels

/-! The actual boundary graph can be tested by an arbitrary function on
gaps which is unchanged across the two ends of every matched band side.
Every physical trim point knows exactly which such value it carries. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
abbrev GlobalGap (d : System D) := Σ b : Bool,Cap.Gap0 d b
def nextGap (v : CapPort.End d) (e : Bool) : GlobalGap d :=
  ⟨CapPort.tag v, Cap.neighboringGap v e⟩
def faceGap {b : Bool} (z : Cap.Port d b) (e : Bool) : GlobalGap d := ⟨b,Cap.adjacent (z,e)⟩

theorem port_gap {b : Bool} (z : Cap.Port d b) (e : Bool) : faceGap z e=nextGap z.1 e := by
  obtain ⟨v,hb⟩ := z; subst b; rfl

variable {α : Type*} (color : GlobalGap d → α)
def sideColor (be : Band d × Bool) := color (nextGap (be.1,false) be.2)

section
variable (stable : ∀ (B : Band d) (e : Bool),color (nextGap (B,false) e)=color (nextGap (B,true) e))
include stable in
theorem color_at_port (v : CapPort.End d) (e : Bool) :
    color (nextGap v e)=sideColor color (v.1,e) := by
  obtain ⟨B,f⟩ := v
  cases f
  · rfl
  · exact (stable B e).symm

include stable in
theorem endpoint_reads_gap (p : Pieces d) (b : Bool) (a : Rect.Ends p) (g : Cap.Gaps p b)
    (hits : Rect.coord p b a∈(Cap.arc g.1).carrier) :
    sideColor color (side p a)=color ⟨b,g.1⟩ := by
  let x := Rect.coord p b a
  have inrim := (Cap.arc_sub g.1 hits).1
  obtain ⟨z,band,pos⟩ := rim_side p b a inrim
  let v : Cap.WingIndex d b := (z,(side p a).2)
  have atX : Cap.trimTip v=x := pos
  have shared : x∈(Cap.arc (Cap.adjacent v)).carrier :=
    atX ▸ Cap.trimTip_adjacent v
  have marked : x∈Cap.marked d b :=
    atX ▸ Cap.trimTip_marked v
  have same : Cap.adjacent v=g.1 := (Cap.at_mark marked).unique shared hits
  have h := color_at_port color stable z.1 (side p a).2
  rw [band] at h
  change sideColor color ((side p a).1,(side p a).2)=_
  rw [←h,←port_gap z (side p a).2]
  exact congrArg color (congrArg (fun k : Cap.Gap0 d b => Sigma.mk b k) same)

include stable in
theorem mark_reads_gap (p : Pieces d) (b : Bool) (g : Cap.Gaps p b) (k : Bool) :
    sideColor color (innerSide p b (Cap.readGap p b (g,k)).1)=color ⟨b,g.1⟩ := by
  let x := (Cap.readGap p b (g,k)).1
  let a := x.2.choose
  have ax : Rect.coord p b a=x.1 := x.2.choose_spec
  change sideColor color (innerSide p b x)=_
  rw [innerSide_eq p b x a ax]
  exact endpoint_reads_gap color stable p b a g (ax ▸ (Cap.flag_mem g.1 k).1)

end
#print axioms endpoint_reads_gap
#print axioms mark_reads_gap
end RegularJordan.ActualSlots.HLevel

-- Section: ActualHorizontalFlux

/-! Cut parity on the very same named multigraph that records the
horizontal arcs or vertical slots. Parallel edges are not collapsed,
and there is no orientation assumption on any of the original pieces. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.TreeFlux
open CurvedJ3.RibbonIncidence Incidence Finset
open scoped Classical
variable {V E A : Type*} [Fintype V] [Fintype E] [AddCommGroup A]

/-- Summing all nodal balances on one side of a bridge isolates that edge.
This works for additive coefficients; reflection-friendly applications
will use ZMod 2. -/
theorem edge_zero (s t : E → V) (w : E → A)
    (closed : ∀ v : V, (∑ e : E,((if s e=v then w e else 0)-(if t e=v then w e else 0)))=0)
    {i : E} {shore : V → Bool} (split : shore (s i)≠shore (t i))
    (others : ∀ e≠i,shore (s e)=shore (t e)) : w i=0 := by
  classical
  let U := Finset.univ.filter (fun v : V => shore v=true)
  have zero := Finset.sum_congr (s₁:=U) rfl (fun v _ => closed v)
  rw [Finset.sum_comm] at zero
  have sub (e : E) : (∑ v ∈ U, ((if s e=v then w e else 0)-(if t e=v then w e else 0))) =
      (if s e ∈ U then w e else 0) - (if t e ∈ U then w e else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [sub,Finset.sum_const_zero,U,
    Finset.mem_filter,Finset.mem_univ,true_and] at zero
  rw [Finset.sum_eq_single i] at zero
  · cases hs : shore (s i) <;> cases ht : shore (t i) <;> simp_all
  · intro e _ ne
    simp [others e ne]
  · simp

theorem tree_zero (s t : E → V) (root : V) (conn : ∀ v,Nonempty (Walk s t root v))
    (size : Nat.card E+1=Nat.card V) (w : E → A)
    (closed : ∀ v : V, (∑ e : E,((if s e=v then w e else 0)-(if t e=v then w e else 0)))=0) :
    ∀ i,w i=0 := by
  classical
  letI : Nonempty V := ⟨root⟩
  have all : (graph s t).Connected :=
    ⟨fun x y => (UncutCircle.walkReach (conn x).some).symm.trans (UncutCircle.walkReach (conn y).some)⟩
  intro i
  obtain ⟨shore,split,only⟩ := cuts_of_euler s t all size i
  exact edge_zero s t w closed split only

theorem two_occurrences {z : ZMod 2} : z+z=0 := by
  calc z+z=z+-z := by rw [ZMod.neg_eq_self_mod_two]
       _=0 := add_neg_cancel z

theorem local_vanish {s t : E → V} (c : Comp s t) (rank : localRank c=0)
    (w : E → ZMod 2)
    (closed : ∀ v : V, (∑ e : E,((if s e=v then w e else 0)+(if t e=v then w e else 0)))=0) :
    ∀ e : CE c,w e.1=0 := by
  classical
  letI := Fintype.ofFinite (CV c)
  letI := Fintype.ofFinite (CE c)
  have size : Nat.card (CE c)+1=Nat.card (CV c) := by
    have h := local_euler c
    omega
  apply tree_zero (localS c) (localT c) (representative c) (local_connected c _) size (fun z => w z.1)
  intro x
  simp only [sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
  let f (e : E) := (if s e=x.1 then w e else 0)+(if t e=x.1 then w e else 0)
  have same (z : CE c) :
      (if localS c z=x then w z.1 else 0)+(if localT c z=x then w z.1 else 0)=f z.1 := by
    simp only [f,Subtype.ext_iff,localS,localT]
  have sub (z : E) (out : cls s t (s z)≠c) : f z=0 := by
    have a : s z≠x.1 := fun eq => out (eq ▸ x.2)
    have b : t z≠x.1 := fun eq => out ((@cls_end V E s t z).trans (eq ▸ x.2))
    simp [f,a,b]
  calc
    _ = ∑ z : CE c,f z.1 := Finset.sum_congr rfl (fun z _ => same z)
    _ = ∑ z∈Finset.univ.filter (fun z => cls s t (s z)=c),f z :=
      (Finset.sum_subtype _ (fun _ => by simp) _).symm
    _ = ∑ z : E,f z := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z _ zN
      exact sub z (fun h => zN (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    _ = 0 := closed x.1

#print axioms tree_zero
#print axioms local_vanish
end RegularJordan.ActualSlots.TreeFlux
