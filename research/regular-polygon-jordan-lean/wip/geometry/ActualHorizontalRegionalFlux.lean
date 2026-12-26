import RegularJordan.ActualHorizontalBound
import RegularJordan.ActualHorizontalParity
import RegularJordan.ActualHorizontalFluxBase
/-! Parity of the named vertical rectangle flux, separately at each
*true* horizontal region of a single residual component. Both trim
endpoints of a given rectangle lie in the same horizontal region. A
cap gap belongs to one region as an actual connected subset of the
real union, rather than by a chosen abstract label. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool)

theorem region_concentration (r : Graph.Level p b) {K : Set Plane} (conn : IsPreconnected K)
    (within : K⊆level p b) {x : Plane} (xK : x∈K) (xr : x∈r.val) : K⊆r.val := by
  obtain ⟨_,⟨q,pq⟩,rfl⟩ := r
  obtain ⟨y,hy⟩ := slot_nonempty b q
  have eq := (ClosedIncidence.real_component (placed d b) (slot_closed b) (slot_connected b) q hy).trans
    (region_formula b q).symm
  rw [←eq] at xr ⊢
  rw [connectedComponentIn_eq xr]
  apply conn.subset_connectedComponentIn xK
  intro z hz
  obtain ⟨a,_,az⟩ := (in_level p b z).mp (within hz)
  exact mem_iUnion.mpr ⟨a,az⟩

theorem region_id (r : Graph.Level p b) {q : Pieces d} {x : Plane} (qx : x∈placed d b q) :
    x∈r.val ↔ Graph.reg d b q=r.val := by
  obtain ⟨_,⟨a,_⟩,rfl⟩ := r
  obtain ⟨y,ay⟩ := slot_nonempty b a
  have e1 := (ClosedIncidence.real_component (placed d b) (slot_closed b) (slot_connected b) q qx).trans
    (region_formula b q).symm
  have e2 := (ClosedIncidence.real_component (placed d b) (slot_closed b) (slot_connected b) a ay).trans
    (region_formula b a).symm
  constructor
  · intro hh
    have h : x∈connectedComponentIn (⋃ j,placed d b j) y := e2.ge hh
    exact e1.symm.trans ((connectedComponentIn_eq h).symm.trans e2)
  · intro he
    exact he ▸ in_region b q qx

variable (color : GlobalGap d → ZMod 2)
variable (stable : ∀ (B : Band d) (e : Bool),color (nextGap (B,false) e)=color (nextGap (B,true) e))
def rectFlux (a : Rect.Selected p) :=
  sideColor color (side p (a,true))+sideColor color (side p (a,false))

-- Testing all boundary classes will eventually allow an arbitrary single
-- selected physical gap as the base point; no connectivity of gaps is an input.
include stable in
theorem regional_flux (r : Graph.Level p b) :
    letI := Fintype.ofFinite (Rect.Selected p)
    (∑ a : Rect.Selected p, if Graph.reg d b a.1.1=r.val then rectFlux p color a else 0)=0 := by
  classical
  letI := Fintype.ofFinite (Rect.Selected p)
  let f (x : range (Rect.coord p b)) := if x.1∈r.val then sideColor color (innerSide p b x) else 0
  have agree (g : Cap.Gaps p b) : f (rimPoint p b g false)=f (rimPoint p b g true) := by
    let K := (Cap.arc g.1).carrier
    have inK (k : Bool) : (rimPoint p b g k).1∈K := (Cap.flag_mem g.1 k).1
    have same : (rimPoint p b g false).1∈r.val ↔ (rimPoint p b g true).1∈r.val := by
      have cc := (Alpha.arc_upstream (Cap.arc g.1)).isArc.isConnected.isPreconnected
      exact ⟨fun h=>region_concentration p b r cc (fun _ hz => Cap.gap_contains p g hz) (inK false) h (inK true),
        fun h=>region_concentration p b r cc (fun _ hz => Cap.gap_contains p g hz) (inK true) h (inK false)⟩
    simp only [f,same,mark_reads_gap color stable p b g]
  have h := double_rim_cancels p b f agree
  have iff (a : Rect.Ends p) : (tipPoint p b a).1∈r.val ↔ Graph.reg d b a.1.1.1=r.val := by
    apply region_id p b r
    exact ⟨Rect.tip (Rect.full p a),Rect.tip_mem _,(pos_formula (Rect.point b (Rect.full p a))).symm⟩
  change (∑ a : Rect.Selected p × Bool,f (tipPoint p b a))=0 at h
  rw [Fintype.sum_prod_type] at h
  have term (a : Rect.Selected p) :
      (∑ k : Bool,f (tipPoint p b (a,k)))=(if Graph.reg d b a.1.1=r.val then rectFlux p color a else 0) := by
    simp only [Fintype.sum_bool,f,iff,innerSide_eq p b _ _ rfl]
    by_cases atR : Graph.reg d b a.1.1=r.val <;> simp [atR,rectFlux]
  simpa only [term] using h

#print axioms regional_flux
end RegularJordan.ActualSlots.HLevel
