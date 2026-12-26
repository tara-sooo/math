import RegularJordan.CollarPortRead
import RegularJordan.ActualCapRegularRows
import RegularJordan.CollarSum

/-! The two physically incident side cells at a genuine corner (or an
internal refined point of a genuine side) determine the sign and angle
of both ends of the residual gap. No tangent on a wild material arc is
computed or assumed. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Collar
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open PhysicalRead CollarCellDirection
open scoped Classical Real
attribute [local instance] Complex.finrank_real_complex_fact
local notation "nxt" => PolygonDissection.ProblemStatement.next
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool)

def RawGap (g : Cap.Gaps p b) (a : Real.Angle) : Prop := ∃ e:Bool,
  enter (senseAt b) p (rimFlag p b g e)=true ∧
  enter (senseAt b) p (rimFlag p b g (!e))=false ∧
  Complex.orientation.oangle (vector p b (rimFlag p b g e)) (vector p b (rimFlag p b g (!e)))=a

variable (C : Cap.Complete d)
variable (c : ℂ) {u : ℂ} {n : ℕ} (hu : u≠0) (hn : 3≤n)
variable (HE : Dynamics.host X Y b=RegularJordan.host c u n)
variable (ch : ∀ i : Fin n,Cap.SideChain d b (vertex c u n i) (vertex c u n (nxt i)))

include hu hn HE in
theorem ordered_gap (g : Cap.Gaps p b) (i j : Fin n) (v : Fin (ch i).n) (w : Fin (ch j).n)
    (before : AffineMap.lineMap (vertex c u n i) (vertex c u n (nxt i)) ((ch i).t v.succ)=
      (Cap.gapVertices p (C b) g).val)
    (after : AffineMap.lineMap (vertex c u n j) (vertex c u n (nxt j)) ((ch j).t w.castSucc)=
      (Cap.gapVertices p (C b) g).val)
    (star : ∀ z : Cap.Port d b,(Cap.gapVertices p (C b) g).val∈Cap.fullClosed z ↔
      z=(ch i).port v ∨ z=(ch j).port w) :
    RawGap p b g (Complex.orientation.oangle (edgeDir c u n i) (edgeDir c u n j)) := by
  let H := wingHere p b (C b) g
  obtain ⟨q,hq⟩ : ∃ q:Bool,(H q).1=(ch i).port v := by
    rcases (gap_ports_complete p b (C b) g _).mp ((star _).mpr (.inl rfl)) with h|h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩
  have diff : (H (!q)).1≠(H q).1 := by
    cases q
    · exact (gap_ports_distinct p b (C b) g).symm
    · exact gap_ports_distinct p b (C b) g
  have inc := (Cap.wing_sub_full (H (!q))) (Cap.center_mem _)
  rw [(wing_specs p b (C b) g (!q)).2.2.2] at inc
  have hq' := ((star _).mp inc).resolve_left (fun eq=>diff (eq.trans hq.symm))
  obtain ⟨a1,f1⟩:=read_cell p b c hu hn HE (C b) g i (ch i) v q hq
  obtain ⟨a2,f2⟩:=read_cell p b c hu hn HE (C b) g j (ch j) w (!q) hq'
  refine ⟨q,f1.mpr before.symm,?_,by rw [a1,a2]⟩
  apply Bool.eq_false_iff.mpr
  intro h
  have eq := after.trans (f2.mp h)
  have diff' := (vertex_injective c hu n).ne (PolygonDissection.SimplePolygonLocal.next_ne_self hn j).symm
  exact ((AffineMap.lineMap_injective ℝ diff').ne ((ch j).t.strictMono Fin.castSucc_lt_succ).ne) eq

include hu hn HE ch in
theorem actual_gap (M : Bool→Finset Plane)
    (marks : M b=Finset.univ.image (vertex c u n)) (g : Cap.Gaps p b) :
    RawGap p b g (if isTip p b M (C b) g then ((2/(n:ℝ)*π:ℝ):Real.Angle) else 0) := by
  let x := (Cap.gapVertices p (C b) g).val
  have readTip : isTip p b M (C b) g=decide (x∈M b) := rfl
  rw [readTip]
  by_cases tip : x∈M b
  · simp only [decide_eq_true tip,if_true]
    rw [marks] at tip
    obtain ⟨k,_,vk⟩:=Finset.mem_image.mp tip
    obtain ⟨i,ik,_,inc⟩ := Cap.regular_corner_star c u hu hn (C b) ch k
    subst k
    let j:=nxt i
    let v:=Cap.endCell (ch i)
    let w:=Cap.startCell (ch j)
    have last : v.succ=Fin.last (ch i).n := Fin.ext (by dsimp [v,Cap.endCell]; have := (ch i).positive; omega)
    have first : w.castSucc=0 := Fin.ext rfl
    have a := ordered_gap p b C c hu hn HE ch g i j v w
      (by rw [last,(ch i).one,AffineMap.lineMap_apply_one];exact vk)
      (by rw [first,(ch j).zero,AffineMap.lineMap_apply_zero];exact vk)
      (fun z=>by rw [show (Cap.gapVertices p (C b) g).val=vertex c u n j from vk.symm];exact inc z)
    exact (positive_turn c hu hn i) ▸ a
  · simp only [decide_eq_false tip,Bool.false_eq_true,if_false]
    let x0 : Cap.Vertex0 d b := ⟨x,(Cap.gapVertices p (C b) g).property.1⟩
    obtain ⟨i,_,k,v,w,e1,e2,at_k,_,inc⟩ := Cap.regular_flat_star c u hu hn (M b)
      (fun j=>marks.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      (congrArg frontier HE) C ch x0 tip
    have a := ordered_gap p b C c hu hn HE ch g i i v w ((at_k _).mpr e1) ((at_k _).mpr e2) inc
    simpa only [Orientation.oangle_self] using a

#print axioms actual_gap
end RegularJordan.ActualSlots.Collar
