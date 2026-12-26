import RegularJordan.ActualCharge

/-! An ordered trace of actual residual material, retaining *which*
numbered vertical fiber is traversed. A bare reachable-pair proposition
does not carry this information. A horizontal contact is equality of
both level and point, including at a singular endpoint. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots
open Set CurvedDudeney RegularPolygonJordan Relation
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : Dynamics.System D}

inductive Trail (d : Dynamics.System D) : State d → State d → Type where
  | nil (a : State d) : Trail d a a
  | contact {a c e} (w : Trail d a c) (eq : site c=site e) : Trail d a e
  | vert {a c} (w : Trail d a c) : Trail d a (flip c)

namespace Trail
def thenTrail {a b c : State d} (v : Trail d a b) : Trail d b c → Trail d a c
  | .nil _ => v
  | .contact w eq => .contact (thenTrail v w) eq
  | .vert w => .vert (thenTrail v w)

def tally {a b : State d} (f : State d→ℤ) : Trail d a b → ℤ
  | .nil _ => 0
  | .contact w _ => tally f w
  | @vert _ _ _ _ _ c w => tally f w+f c

theorem then_tally {a b c : State d} (v : Trail d a b) (w : Trail d b c) (f : State d→ℤ) :
    (thenTrail v w).tally f=v.tally f+w.tally f := by
  induction w with
  | nil => simp [thenTrail,tally]
  | contact w eq ih => exact ih
  | vert w ih => simp only [thenTrail,tally,ih,add_assoc]

theorem legal {a b : State d} : Trail d a b → ReflTransGen (Move d) a b
  | .nil _ => .refl
  | .contact w eq => (legal w).tail (SlotMotion.Move.contact (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  | .vert w => (legal w).tail (flip_move _)

theorem flip_flip (c : State d) : flip (flip c)=c := by
  obtain ⟨b,q,x,hx⟩ := c
  cases b <;> rfl

def retarget {a b c : State d} (w : Trail d a b) (eq : b=c) : Trail d a c := eq ▸ w

def unflip (c : State d) : Trail d (flip c) c :=
  (Trail.vert (Trail.nil (flip c))).retarget (flip_flip c)

def reverse {a b : State d} (w : Trail d a b) : Trail d b a := by
  induction w with
  | nil => exact Trail.nil _
  | contact w eq ih => exact (Trail.contact (Trail.nil _) eq.symm).thenTrail ih
  | @vert c w ih => exact (unflip c).thenTrail ih

theorem cast_tally {a b c : State d} (e : b=c) (w : Trail d a b) (f : State d→ℤ) :
    (e ▸ w : Trail d a c).tally f=w.tally f := by subst c; rfl

theorem reverse_tally {a b : State d} (w : Trail d a b) (f : State d→ℤ)
    (same : ∀ c,f (flip c)=f c) : w.reverse.tally f=w.tally f := by
  induction w with
  | nil => rfl
  | contact w eq ih =>
    change (thenTrail (contact (nil _) eq.symm) w.reverse).tally f=_
    rw [then_tally]
    exact (zero_add _).trans ih
  | @vert c w ih =>
    change ((unflip c).thenTrail w.reverse).tally f=w.tally f+f c
    rw [then_tally,unflip,retarget,cast_tally,ih]
    change (0+f (flip c))+w.tally f=_
    rw [zero_add,same,add_comm]

#print axioms then_tally
#print axioms reverse_tally
end Trail
end RegularJordan.ActualSlots
