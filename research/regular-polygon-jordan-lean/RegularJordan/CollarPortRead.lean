import RegularJordan.CollarPlacedRead
import RegularJordan.CollarGapPorts
import RegularJordan.ActualCapRegular
import RegularJordan.ActualCapVertexGaps

/-! Determine a real trim occurrence on an ordered regular side cell.
Its material direction is the forward normalised chord; it enters the
residual drawing exactly on the upper end of that positively ordered
cell. The enumeration of cap ports itself may follow the opposite
direction. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Collar
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open PhysicalRead CollarCellDirection JordanDissection.PolygonalCoordinates
open scoped Classical
local notation "nxt" => PolygonDissection.ProblemStatement.next
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool) (c : ℂ) {r : ℂ} {n : ℕ} (hr : r≠0) (hn : 3≤n)
variable (he : Dynamics.host X Y b=RegularJordan.host c r n)
variable (full : (⋃ z:Cap.Port d b,Cap.fullClosed z)=Cap.rim d b) (g : Cap.Gaps p b)

include hr hn he in
theorem read_cell (i : Fin n)
    (ch : Cap.SideChain d b (vertex c r n i) (vertex c r n (nxt i)))
    (j : Fin ch.n) (e : Bool) (port : (wingHere p b full g e).1=ch.port j) :
    vector p b (rimFlag p b g e)=edgeDir c r n i ∧
    (enter (senseAt b) p (rimFlag p b g e)=true ↔
      (Cap.gapVertices p full g).val=AffineMap.lineMap (vertex c r n i) (vertex c r n (nxt i)) (ch.t j.succ)) := by
  let f:=here p b g e
  let w:=wingHere p b full g e
  let v:=w.1
  let a:=vertex c r n i
  let q:=vertex c r n (nxt i)
  let x:=AffineMap.lineMap a q (ch.t j.castSucc)
  let y:=AffineMap.lineMap a q (ch.t j.succ)
  have ne : a≠q := (vertex_injective c hr n).ne (PolygonDissection.SimplePolygonLocal.next_ne_self hn i).symm
  have dir := wing_specs p b full g e
  have hs : RouteRead.point b f.1 (Flags.time f.1.1 f.2)∈Cap.fullClosed v := by
    rw [dir.1 _ (subset_closure (Flags.inside _ _))]
    exact Cap.wing_sub_full w (Cap.trimTip_wing w)
  have sub : Cap.fullClosed v⊆segment ℝ a q := (Cap.side_ports_exact ch v).mp ⟨j,port.symm⟩
  have tan := regular_tangent b f.1 f.2 c hr hn i he (sub hs)
  have fullAxis : unit (RouteRead.point b f.1 f.1.1.hi-RouteRead.point b f.1 f.1.1.lo)=unit (Cap.foot v-Cap.head v) := by
    have eq (k : Bool) : RouteRead.point b f.1 (Flags.time f.1.1 k) =
        CapPort.point v.val (Flags.time f.1.1 k) :=
      dir.1 _ (subset_closure (Flags.inside f.1.1 k))
    exact (congrArg unit (congrArg₂ (· - ·) (eq true) (eq false))).trans (trim_direction v.val)
  have order : (Cap.head v=x ∧ Cap.foot v=y) ∨ (Cap.foot v=x ∧ Cap.head v=y) := by
    rw [show v=ch.port j from port]
    exact Cap.cell_endpoint_order ch ne j
  have xy : x≠y := (AffineMap.lineMap_injective ℝ ne).ne (ch.t.strictMono Fin.castSucc_lt_succ).ne
  have oo := Cap.cell_vector ch j
  have shape : (if senseAt b f.1 then unit (Cap.foot v-Cap.head v) else -unit (Cap.foot v-Cap.head v))=
      unit (q-a) := by
    rw [←fullAxis,←tangent_shape]
    exact tan
  have M := @sign_at_upper x y (Cap.head v) (Cap.foot v) a q xy ne (senseAt b f.1) f.2
    (order.imp_right And.symm) ⟨_,oo.1,oo.2⟩ shape
  have center : (if f.2 then Cap.foot v else Cap.head v)=(Cap.gapVertices p full g).val := by
    have read (z : Cap.WingIndex d b) : (if z.2 then Cap.foot z.1 else Cap.head z.1)=Cap.center z := by
      obtain ⟨z,t⟩ := z
      cases t <;> rfl
    exact (read w).trans dir.2.2.2
  refine ⟨congrArg CollarMotion.Z tan,?_⟩
  change decide (f.2=senseAt b f.1)=true ↔ _
  simpa only [decide_eq_true_eq,center] using M

end RegularJordan.ActualSlots.Collar
#print axioms RegularJordan.ActualSlots.Collar.read_cell
