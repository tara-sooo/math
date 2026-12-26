import RegularJordan.ActualHorizontalLocation
import RegularJordan.ActualCapGaps
/-! Each true trim-end at either placement is incident to a uniquely
identified *global band side* (the band and the real left/right trim
parameter). Two seam occurrences at the same position cannot carry
independent side labels. At the rim this is the band-side endpoint on a
specific cap port, not merely a matching coordinate somewhere on the rim. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

def visitEnd (p : Pieces d) (a : Rect.Ends p) := Rect.matching d (Rect.full p a)
def side (p : Pieces d) (a : Rect.Ends p) : Band d × Bool := ((visitEnd p a).1.1,(visitEnd p a).2)
theorem visit_end_spec (p : Pieces d) (b : Bool) (a : Rect.Ends p) :
    intrinsic d (Rect.read p b a).1=Flags.key (visitEnd p a) :=
  (Flags.at_tag (visitEnd p a) b).choose_spec.2

theorem crosses_side (p : Pieces d) (b : Bool) (a : Rect.Ends p) :
    (side p a).1.crosses (Flags.time (side p a).1 (side p a).2) (Rect.read p b a).1 :=
  ⟨(visitEnd p a).1.2,visit_end_spec p b a⟩

theorem same_side (p : Pieces d) (b : Bool) {a c : Rect.Ends p}
    (eq : Rect.coord p b a=Rect.coord p b c) : side p a=side p c := by
  have epos := (Rect.read_pos p b a).trans (eq.trans (Rect.read_pos p b c).symm)
  rcases (Flags.location _ _).mp epos with direct|swapped
  · exact congrArg (side p) (Rect.read_injective p b direct)
  · let B := (side p a).1
    let k := (side p a).2
    have step := (B.at_seam (Flags.inside B k) _ (crosses_side p b a)).1
    change B.crosses (Flags.time B k) (Flags.mate (Rect.read p b a)).1 at step
    rw [swapped] at step
    obtain ⟨j,hj⟩ := step
    have he : Flags.key ((⟨B,j⟩ : Visit d),k)=Flags.key (visitEnd p c) :=
      hj.symm.trans (visit_end_spec p b c)
    have ev := (Flags.key_injective d) he
    have z := congrArg (fun t : Visit d × Bool => (t.1.1,t.2)) ev
    exact z

theorem rim_side (p : Pieces d) (b : Bool) (a : Rect.Ends p)
    (rim : Rect.coord p b a∈Cap.rim d b) :
    ∃ z : Cap.Port d b,z.1.1=(side p a).1 ∧
      CapPort.point z.1 (Flags.time z.1.1 (side p a).2)=Rect.coord p b a := by
  let u := Rect.read p b a
  have out : u.1∈exterior d := by
    change Flags.pos u ∈ frontier (Dynamics.host X Y u.1.1.1)
    rw [u.2.1,Rect.read_pos]; exact rim
  obtain ⟨e,hb,hpos⟩ := CapPort.only_ends _ (Flags.inside _ _) out (crosses_side p b a)
  exact ⟨⟨((side p a).1,e),hb.trans u.2.1⟩,rfl,hpos.trans (Rect.read_pos p b a)⟩

-- This equivalence lets a local flux computation use *the actual position*
-- of both copies, so that no arbitrary ordering of coincident ends arises.
def innerSide (p : Pieces d) (b : Bool) (x : range (Rect.coord p b)) : Band d × Bool :=
  side p x.2.choose

theorem innerSide_eq (p : Pieces d) (b : Bool) (x : range (Rect.coord p b))
    (a : Rect.Ends p) (xa : Rect.coord p b a=x.1) : innerSide p b x=side p a :=
  same_side p b (x.2.choose_spec.trans xa.symm)

#print axioms same_side
#print axioms rim_side
end RegularJordan.ActualSlots.HLevel
