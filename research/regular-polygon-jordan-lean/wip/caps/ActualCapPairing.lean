import RegularJordan.ActualCapAccess
import RegularJordan.ActualCapLabels

/-! # Matched actual rim records preserve their two neighboring gap components

Use one of the two original trim parameters and follow its whole legal
path. A reflection is harmless: the two neighboring components are matched
by that parameter, not by an assumed common clockwise orientation.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function Relation
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

theorem contains_site_iff (p : Pieces d) (a : ActualSlots.State d) :
    contains p (site a) ↔ linked p a.slot := by
  constructor
  · rintro ⟨c,hc,eq⟩
    exact extend (a := c) (c := a) hc eq
  · exact fun h => ⟨a,h,rfl⟩

theorem same_component (p : Pieces d) {a c : ActualSlots.State d} (h : ReflTransGen (Move d) a c) :
    contains p (site a) ↔ contains p (site c) := by
  have step : linked a.slot c.slot := walk_stays (p := a.slot) .refl h
  rw [contains_site_iff,contains_site_iff]
  exact ⟨fun hp => hp.trans step,fun hp => hp.trans (linked_symm step)⟩

def tipSite (v : CapPort.End d) (e : Bool) :=
  (CapPort.tag v,CapPort.point v (Flags.time v.1 e))

/-- The two outer trim sites are joined by a genuine path in the residual
system. These sites are true cap points, not just assigned colors. -/
theorem band_side_path (B : Band d) (e : Bool) :
    ∃ a c : ActualSlots.State d, site a=tipSite (B,false) e ∧ site c=tipSite (B,true) e ∧
      ReflTransGen (Move d) a c := by
  let t := Flags.time B e
  have ht : t∈B.1.1 := Flags.inside _ _
  obtain ⟨u,eu,bu,hp,_,cu⟩ := CapPort.state (B,false) ht
  obtain ⟨v,ev,bv,hq,_,_⟩ := CapPort.state (B,true) ht
  have ex : encode d u=t := eu.trans (B.route.eval 0 ht).symm
  have last : (F d)^[B.route.time] u=v := by
    apply encode_injective d
    rw [← Conjugacy.iterates (encode d) (realF_encode d),ex,(B.route.first t ht).2.2.2.1]
    exact ev.symm
  obtain ⟨j,hj⟩ := cu
  have hu := flags_survive u (z := (⟨B,j⟩,e)) hj
  obtain ⟨a,c,ha,hc,path⟩ := follow_survivor u hu B.route.time
  rw [last] at hc
  exact ⟨a,c,Prod.ext (ha.1.trans bu) (ha.2.2.trans hp),Prod.ext (hc.1.trans bv) (hc.2.2.trans hq),path⟩

def InComponent (p : Pieces d) {b : Bool} (g : Gap0 d b) :=
  ∃ x ∈ (arc g).carrier, contains p (b,x)

theorem inComponent_at (p : Pieces d) {b : Bool} (g : Gap0 d b) {x : Plane} (hx : x∈(arc g).carrier) :
    InComponent p g ↔ contains p (b,x) := ⟨fun h => gap_contains p ⟨g,h⟩ hx,fun h => ⟨x,hx,h⟩⟩

def neighboringGap (v : CapPort.End d) (e : Bool) : Gap0 d (CapPort.tag v) :=
  adjacent (⟨v,rfl⟩,e)

theorem neighboring_mark (v : CapPort.End d) (e : Bool) :
    (tipSite v e).2 ∈ (arc (neighboringGap v e)).carrier := trimTip_adjacent (⟨v,rfl⟩,e)

theorem paired_gap_components (p : Pieces d) (B : Band d) (e : Bool) :
    InComponent p (neighboringGap (B,false) e) ↔ InComponent p (neighboringGap (B,true) e) := by
  obtain ⟨a,c,ha,hc,path⟩ := band_side_path B e
  rw [inComponent_at p _ (neighboring_mark (B,false) e),inComponent_at p _ (neighboring_mark (B,true) e)]
  change contains p (tipSite (B,false) e) ↔ contains p (tipSite (B,true) e)
  rw [← ha,← hc]
  exact same_component p path

#print axioms band_side_path
#print axioms paired_gap_components
end RegularJordan.ActualSlots.Cap
