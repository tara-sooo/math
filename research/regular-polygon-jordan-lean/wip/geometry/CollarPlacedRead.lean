import RegularJordan.PolyRegularRimSign
import RegularJordan.PolyFlagDir
import RegularJordan.CollarRoute
import RegularJordan.CollarCellDirection
import RegularJordan.CollarTransport

/-! One actual read of a material in each placement. Positive traversals
are fixed once on each old owner. At an internal seam the two readings
refer to the very same strip parameter throughout, not just coincident
trim points or parallel lines. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Collar
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open PhysicalRead CurvedJ3.PolyReplace JordanDissection.PolygonalCoordinates
open CollarCellDirection
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

def chosen (v : Visit d) := PhysicalRead.model d v.owner ⟨⟨v,rfl⟩⟩
def tangent (b : Bool) (v : Visit d) := (chosen v).outputDir ⟨v,rfl⟩ b
def strand (p : Pieces d) (z : Rect.Ends p) := Rect.matching d (Rect.full p z)
def vector (p : Pieces d) (b : Bool) (z : Rect.Ends p) : ℂ := CollarMotion.Z (tangent b (strand p z).1)

theorem tangent_norm (v : Visit d) (b : Bool) : ‖tangent b v‖=1 :=
  (chosen v).output_dir_unit ⟨v,rfl⟩ b

theorem vector_ne (p : Pieces d) (b : Bool) (z : Rect.Ends p) : vector p b z≠0 := by
  intro eq
  have h : tangent b (strand p z).1=0 :=
    CollarMotion.Z.injective (eq.trans CollarMotion.Z.map_zero.symm)
  have n := tangent_norm (strand p z).1 b
  rw [h,norm_zero] at n
  exact zero_ne_one n

theorem tangent_motion (v : Visit d) : tangent true v=
    if PolygonDissection.LeafRigidOrientation.orientation (rigid (D.motion v.owner))=1
    then (D.motion v.owner).toRealAffineIsometryEquiv.linearIsometryEquiv (tangent false v)
    else -((D.motion v.owner).toRealAffineIsometryEquiv.linearIsometryEquiv (tangent false v)) :=
  (chosen v).output_dir_transport ⟨v,rfl⟩

theorem sense_motion (v : Visit d) : senseAt true v=movedAlong (senseAt false) v := by
  let w : Index d v.owner := ⟨v,rfl⟩
  have h : Nonempty (Index d v.owner) := ⟨w⟩
  change senseAt true w.val=movedAlong (senseAt false) w.val
  rw [senseAt_of true w h,movedAlong,senseAt_of false w h]
  simp only [Bool.true_eq_true,if_true,Bool.false_eq_true,if_false,pushedBit]
  by_cases pos : PolygonDissection.LeafRigidOrientation.orientation (rigid (D.motion v.owner))=1
  · simp [pos,w]
  · simp [pos,w]

theorem vector_motion (p : Pieces d) (z : Rect.Ends p) :
    let f:=D.motion z.1.val.val.1
    vector p true z=if PolygonDissection.LeafRigidOrientation.orientation (rigid f)=1
      then CollarMotion.linear f (vector p false z) else -(CollarMotion.linear f (vector p false z)) := by
  let v:=(strand p z).1
  have own : v.owner=z.1.val.val.1 := congrArg Prod.fst (Rect.actual (Rect.full p z)).choose_spec
  change CollarMotion.Z (tangent true v)=_
  rw [tangent_motion]
  by_cases k : PolygonDissection.LeafRigidOrientation.orientation (rigid (D.motion v.owner))=1
  · rw [if_pos k]
    rw [own] at k ⊢
    rw [if_pos k]
    exact (CollarMotion.linear_on_plane _ _).symm
  · rw [if_neg k,map_neg]
    rw [own] at k ⊢
    rw [if_neg k]
    exact congrArg Neg.neg (CollarMotion.linear_on_plane _ _).symm

theorem read_point (v : Visit d) (e b : Bool) :
    PhysicalRead.Model.outputPoint (⟨v,rfl⟩ : Index d v.owner) e b =
      RouteRead.point b v (Flags.time v.1 e) := by cases b <;> rfl

theorem tangent_shape (b : Bool) (v : Visit d) :
    tangent b v=if senseAt b v then
      unit (RouteRead.point b v v.1.hi-RouteRead.point b v v.1.lo) else
     -unit (RouteRead.point b v v.1.hi-RouteRead.point b v v.1.lo) := by
  let w : Index d v.owner:=⟨v,rfl⟩
  have h := senseAt_of b w ⟨w⟩
  change senseAt b v=_ at h
  rw [h]
  cases b <;> simp only [tangent,chosen,PhysicalRead.Model.outputDir,
    Bool.false_eq_true,if_false,if_true,SeamSign.directed]
  all_goals split <;> first | rfl | exact SeamSign.normalized_reverse _ _

theorem regular_tangent (b : Bool) (v : Visit d) (e : Bool) (c : ℂ) {r : ℂ} {n : ℕ}
    (hr : r≠0) (hn : 3≤n) (j : Fin n) (hostEq : Dynamics.host X Y b=RegularJordan.host c r n)
    (onSide : RouteRead.point b v (Flags.time v.1 e)∈segment ℝ (RegularJordan.vertex c r n j)
      (RegularJordan.vertex c r n (PolygonDissection.ProblemStatement.next j))) :
    tangent b v=unit (RegularJordan.vertex c r n (PolygonDissection.ProblemStatement.next j)-
      RegularJordan.vertex c r n j) := by
  apply actual_regular_wall (chosen v) (⟨v,rfl⟩ : Index d v.owner) e b c hr hn j hostEq
  rwa [read_point]

theorem true_owner_ne (b : Bool) {z q : Visit d × Bool} (ne : z≠q)
    (same : RouteRead.point b z.1 (Flags.time z.1.1 z.2)=RouteRead.point b q.1 (Flags.time q.1.1 q.2)) :
    z.1.owner≠q.1.owner := by
  intro own
  apply ne
  apply Flags.key_injective d
  apply Prod.ext own
  cases b
  · exact same
  · change D.motion z.1.owner (_)=D.motion q.1.owner (_) at same
    rw [own] at same
    exact (D.motion q.1.owner).injective same

theorem inner_flags (p : Pieces d) (b : Bool) (i : Rect.Interior p b) :
    let endAt (e:Bool):=(chart p b).symm (.inl i,e)
    enter (senseAt b) p (endAt false)≠enter (senseAt b) p (endAt true) ∧
    vector p b (endAt false)= -vector p b (endAt true) := by
  let t (e : Bool) := (chart p b).symm (Sum.inl i,e)
  let z:=strand p (t false)
  let q:=strand p (t true)
  have ne : z≠q := by
    intro eq
    have xy : Rect.read p b (t false)=Rect.read p b (t true) := congrArg (Flags.occurrences d b) eq
    have bt := (chart p b).symm.injective (Rect.read_injective p b xy)
    exact Bool.false_ne_true (congrArg Prod.snd bt)
  obtain ⟨B,E,path⟩:=RouteRead.same_parameter b ne (inner_mate p b i)
  have endpoint (k : Bool) : RouteRead.point b z.1 (Flags.time z.1.1 k)=
      RouteRead.point b q.1 (Flags.time q.1.1 k) := by
    rw [←B];exact path _ (subset_closure (Flags.inside _ _))
  have meet := (endpoint z.2).trans (congrArg (fun k=>RouteRead.point b q.1 (Flags.time q.1.1 k)) E)
  have opp : tangent b z.1= -tangent b q.1 := by
    apply (chosen z.1).opposite_actual_seam (chosen q.1) ⟨_,rfl⟩ ⟨_,rfl⟩ z.2 q.2 b (true_owner_ne b ne meet)
    simpa only [read_point] using meet
  have same : unit (RouteRead.point b z.1 z.1.1.hi-RouteRead.point b z.1 z.1.1.lo) =
      unit (RouteRead.point b q.1 q.1.1.hi-RouteRead.point b q.1 q.1.1.lo) :=
    congrArg unit (congrArg₂ (·-·) (endpoint true) (endpoint false))
  have rev : senseAt b z.1≠senseAt b q.1 := by
    intro signs
    have h : tangent b z.1=tangent b q.1 := by
      rw [tangent_shape,tangent_shape,signs,same]
    have n : tangent b q.1≠0 := by
      intro eq
      have norm := tangent_norm q.1 b
      rw [eq,norm_zero] at norm
      exact zero_ne_one norm
    exact ne_neg _ n (h.symm.trans opp)
  refine ⟨?_,?_⟩
  · change decide (z.2=senseAt b z.1)≠decide (q.2=senseAt b q.1)
    rw [E]
    cases q.2 <;> cases eq : senseAt b z.1 <;> cases eq' : senseAt b q.1 <;> simp_all
  · change CollarMotion.Z (tangent b z.1)= -CollarMotion.Z (tangent b q.1)
    rw [opp,map_neg]

#print axioms vector_motion
#print axioms inner_flags
end RegularJordan.ActualSlots.Collar
