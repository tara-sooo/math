import RegularJordan.NoSingleRim
import RegularJordan.ActualCapFull
import RegularJordan.ActualIncidenceGraph

/-! Uncut cylinders are counted using actual complete cap records, not a
postulated assignment of intervals to owners. A cap band ending on the same
cap from which it started is still counted twice in the cover. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}
local instance portFintype (d : System D) (b : Bool) : Fintype (Port d b) := Fintype.ofFinite _

def owner (z : Port d b) := (z.1.1.route.chart (CapPort.stage z.1)).1.2.1

theorem full_on_owner (z : Port d b) : fullClosed z ⊆ piece D b (owner z) := by
  let R := z.1.1.route
  let a := CapPort.stage z.1
  rintro _ ⟨t,ht,rfl⟩
  have hc : t ∈ closure z.1.1.1.1 := by
    rwa [(limits_spec _).2,closure_Ioo (limits_spec _).1.ne]
  have h := (R.chart a).2.1.2.1 (R.on_closed_carrier a hc)
  have g := ((partition D (CapPort.tag z.val)).closed (owner z)).closure_eq.le
    (frontier_subset_closure h)
  exact (Set.ext_iff.mp (congrArg (fun c => piece D c (owner z)) z.property) _).mp g

theorem owner_visited (z : Port d b) : Nonempty (Index d (owner z)) := by
  let t := z.1.1.lo
  have ht : t ∈ z.1.1.1.1 := z.1.1.trim.2 (left_mem_Icc.mpr z.1.1.trim.1.le)
  let R := z.1.1.route
  let a := CapPort.stage z.1
  obtain ⟨u,hu,_,_,_,j,hj⟩ := CapPort.state z.1 ht
  obtain ⟨w,hw,_,_,i,_⟩ := R.lifting a ht
  have eq : u=w := encode_injective d (hu.trans ((hw.trans (R.eval a ht)).symm))
  have key := congrArg Prod.fst hj
  rw [intrinsic_formula] at key
  exact ⟨⟨⟨z.1.1,j⟩,key.symm.trans (eq ▸ i)⟩⟩

theorem unused_port_labels {m : Bool → Finset Plane} (hm : Retains d m) (hs : Sides d m b) :
    (Finset.univ \ Finset.univ.image (owner (d:=d) (b:=b))).card ≤ 1 := by
  let H := partition D b
  exact uncut_at_most_one _ H.jordan H.cover H.disj fullClosed owner (full_cover hm hs).ge full_on_owner

/-- Within the real residual component, a whole slot is identified by its
owner: the corresponding owner circle was never cut, and hence has one slot. -/
def wholeOwner {p : Pieces d} (z : Graph.Whole p) : Fin 3 := z.1.1.1

theorem wholeOwner_injective (p : Pieces d) : Injective (wholeOwner (p:=p)) := by
  rintro ⟨⟨⟨i,j⟩,ha⟩,hn⟩ ⟨⟨⟨k,l⟩,hb⟩,hk⟩ e
  change i=k at e
  subst k
  have h : (parts d i).count = 1 := ((parts d i).whole hn).1
  have hj := j.isLt
  have hl := l.isLt
  have e : j=l := Fin.ext (by omega)
  subst l
  rfl

theorem at_most_one_whole (p : Pieces d) {m : Bool → Finset Plane}
    (hm : Retains d m) (hs : Sides d m b) : Nat.card (Graph.Whole p) ≤ 1 := by
  classical
  let Z := Finset.univ \ Finset.univ.image (owner (d:=d) (b:=b))
  let f : Graph.Whole p → ↥Z := fun q => ⟨wholeOwner q,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by
    rintro he
    obtain ⟨z,_,eq⟩ := Finset.mem_image.mp he
    exact q.property.false (eq ▸ owner_visited z).some⟩⟩
  have inj : Injective f := fun q r h => wholeOwner_injective p (congrArg Subtype.val h)
  have small := Nat.card_le_card_of_injective f inj
  have cardZ : Nat.card ↥Z=Z.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [cardZ] at small
  exact small.trans (unused_port_labels hm hs)

#print axioms full_on_owner
#print axioms owner_visited
#print axioms at_most_one_whole
end RegularJordan.ActualSlots.Cap
