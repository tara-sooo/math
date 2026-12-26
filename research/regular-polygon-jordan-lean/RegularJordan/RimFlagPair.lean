import RegularJordan.ActualCapLabels
import CurvedJ3.StarOrder

/-! Two switches on *actual true (untrimmed) endpoints*. One crosses
the named return band and the other changes records at the same refined
vertex of the same cap. No independent permutation or face itinerary is
part of the input. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap.Circuit
open Set Function Equiv CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

abbrev Flag (d : System D) := CapPort.End d × Bool
abbrev BandSide (d : System D) := Band d × Bool
def onBand (f : Flag d) : BandSide d := (f.1.1,f.2)
def switchBand (f : Flag d) : Flag d := ((f.1.1,!f.1.2),f.2)
theorem involBand : Involutive (switchBand (d:=d)) := by rintro ⟨⟨B,b⟩,c⟩; cases b <;> rfl
def bandFlip (d : System D) : Perm (Flag d) := (involBand (d:=d)).toPerm _
theorem band_free (f : Flag d) : bandFlip d f≠f := by
  obtain ⟨⟨B,b⟩,e⟩ := f
  cases b <;> simp [bandFlip,Involutive.toPerm,switchBand]
theorem band_fiber : CurvedJ3.StarOrder.Fiber (onBand (d:=d)) (bandFlip d) where
  onto := fun ⟨B,e⟩ => ⟨((B,false),e),rfl⟩
  stay := fun _ => rfl
  partners := by
    rintro ⟨⟨B,b⟩,e⟩ ⟨⟨C,c⟩,f⟩ eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    cases b <;> cases c <;> (first | exact Or.inl rfl | exact Or.inr rfl)

def tag (f : Flag d) := CapPort.tag f.1
def asLocal (f : Flag d) : WingIndex d (tag f) := (⟨f.1,rfl⟩,f.2)
def global {b : Bool} (v : WingIndex d b) : Flag d := (v.1.val,v.2)
def location (f : Flag d) : Bool × Plane := (tag f,center (asLocal f))
theorem location_local {b : Bool} (w : WingIndex d b) : location (global w)=(b,center w) := by
  obtain ⟨⟨z,hz⟩,e⟩ := w
  subst b; rfl

theorem unique_endpoint {b : Bool} {x : Plane} (refinedX : x ∈ refined d b)
    (z : Port d b) (hz : x∈fullClosed z) : ∃! e : Bool, center (z,e)=x := by
  have no : x ∉ fullOpen z := fun v => refinedX.2 (mem_iUnion.mpr ⟨z,v⟩)
  have endpt : x=head z ∨ x=foot z := by
    by_contra noEnd
    exact no ((full_trim z).ge ⟨hz,noEnd⟩)
  rcases endpt with rfl|rfl
  · refine ⟨false,rfl,?_⟩
    intro e h
    cases e
    · rfl
    · exact ((proper z) h.symm).elim
  · refine ⟨true,rfl,?_⟩
    intro e h
    cases e
    · exact ((proper z) h).elim
    · rfl

variable (full : ∀ b,(⋃ z : Port d b,fullClosed z)=rim d b)

include full in
theorem exactly_two (f : Flag d) : ∃ i j : Flag d, i≠j ∧ ∀ k : Flag d,
    location k=location f ↔ k=i ∨ k=j := by
  let b := tag f
  let x := center (asLocal f)
  have hx : x∈refined d b := center_refined _
  obtain ⟨n,m,ne,both⟩ := true_degree_two (full b) hx
  obtain ⟨u,nu,un⟩ := unique_endpoint hx n ((both n).mpr (Or.inl rfl))
  obtain ⟨v,mv,um⟩ := unique_endpoint hx m ((both m).mpr (Or.inr rfl))
  let i := global (n,u)
  let j := global (m,v)
  have hi : location i=location f := (location_local (n,u)).trans (Prod.ext rfl nu)
  have hj : location j=location f := (location_local (m,v)).trans (Prod.ext rfl mv)
  refine ⟨i,j,fun h => ne (Subtype.ext (congrArg Prod.fst h)),?_⟩
  intro k
  constructor
  · intro h
    have tk : CapPort.tag k.1=b := congrArg (fun z : Bool × Plane => z.1) h
    let w : Port d b := ⟨k.1,tk⟩
    have gl : global (w,k.2)=k := rfl
    have same : center (w,k.2)=x := congrArg (fun z : Bool × Plane => z.2) (((location_local (w,k.2)).symm.trans
      ((congrArg location gl).trans h)))
    have mem : x∈fullClosed w := same ▸ wing_sub_full (w,k.2) (center_mem _)
    rcases (both w).mp mem with eq|eq
    · have e : k.2=u := un k.2 ((congrArg (fun z : Port d b => center (z,k.2)) eq).symm.trans same)
      exact Or.inl (Prod.ext (congrArg Subtype.val eq) e)
    · have e : k.2=v := um k.2 ((congrArg (fun z : Port d b => center (z,k.2)) eq).symm.trans same)
      exact Or.inr (Prod.ext (congrArg Subtype.val eq) e)
  · rintro (rfl|rfl)
    · exact hi
    · exact hj

include full in
private theorem other (f : Flag d) : ∃! g : Flag d, location g=location f ∧ g≠f := by
  obtain ⟨i,j,ne,both⟩ := exactly_two full f
  rcases (both f).mp rfl with he|he
  · refine ⟨j,⟨(both j).mpr (Or.inr rfl),fun h=>ne (he.symm.trans h.symm)⟩,?_⟩
    rintro k ⟨loc,hk⟩
    exact ((both k).mp loc).resolve_left (fun h=>hk (h.trans he.symm))
  · refine ⟨i,⟨(both i).mpr (Or.inl rfl),fun h=>ne (h.trans he)⟩,?_⟩
    rintro k ⟨loc,hk⟩
    exact ((both k).mp loc).resolve_right (fun h=>hk (h.trans he.symm))

def turn (f : Flag d) : Flag d := (other full f).choose
theorem turn_at (f : Flag d) : location (turn full f)=location f ∧ turn full f≠f :=
  (other full f).choose_spec.1
theorem involGap : Involutive (turn full) := by
  intro f
  exact ((other full (turn full f)).choose_spec.2 f ⟨(turn_at full f).1.symm,(turn_at full f).2.symm⟩).symm
def gapFlip : Perm (Flag d) := (involGap full).toPerm _
#print axioms exactly_two
#print axioms involGap
end RegularJordan.ActualSlots.Cap.Circuit
