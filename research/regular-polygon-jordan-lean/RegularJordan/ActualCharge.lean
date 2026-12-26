import RegularJordan.ActualMotion
import RegularJordan.ActualSeam

/-! # Exceptional cuts stay in the component charged by the physical path

The first singular endpoint is connected to its cut by the actual
residual trajectory, not merely by a word of isometries. Consequently
an injection into internal sites restricts to each component separately.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots
open RegularPolygonJordan CurvedDudeney Set Relation
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : Dynamics.System D}

def realizes (p : State d) (u : Dynamics.State d) : Prop :=
  p.level = u.1.1 ∧ label d p.slot = u.1.2.1 ∧ position d p = u.1.2.2

theorem realize {u : Dynamics.State d} (h : survives u) :
    ∃ p : State d, realizes p u := by
  obtain ⟨p,hb,hi,_,hp⟩ := point_in_slot d h u.1.1
  refine ⟨p,hb,?_,?_⟩
  · rw [hi,Dynamics.intrinsic_formula]
  · rw [hp,Dynamics.intrinsic_formula]
    cases ht : u.1.1 <;> simp [Dynamics.pull]
    rfl

def flip (a : State d) : State d := ⟨!a.level,a.slot,a.intrinsic,a.inside⟩

theorem flip_move (a : State d) : Move d a (flip a) := by
  obtain ⟨b,v,x,hx⟩ := a
  cases b
  · exact SlotMotion.Move.forward _ _ _
  · exact SlotMotion.Move.back _ _ _

theorem flip_position (a : State d) :
    position d (flip a) = Dynamics.motionAt D a.level (label d a.slot) (position d a) := by
  obtain ⟨b,v,x,hx⟩ := a
  cases b
  · rfl
  · exact ((D.motion (label d v)).symm_apply_apply x).symm

/-- The seam step and the vertical step have the correct real coordinate
and the correct level, so they give two legal moves. -/
theorem advance {a b : State d} {u : Dynamics.State d}
    (ha : realizes a u) (hb : realizes b (Dynamics.F d u)) : Move d (flip a) b := by
  apply SlotMotion.Move.contact
  · change (!a.level) = b.level
    rw [ha.1,hb.1]
    obtain ⟨⟨c,i,x⟩,hu⟩ := u
    cases c <;> rfl
  · change position d (flip a) = position d b
    rw [flip_position,ha.1,ha.2.1,ha.2.2,hb.2.2,Dynamics.F_point]

theorem follow {u : Dynamics.State d} {n : ℕ}
    (hit : (Dynamics.F d)^[n] u ∈ Dynamics.singular d) :
    ∃ a b : State d, realizes a u ∧ realizes b ((Dynamics.F d)^[n] u) ∧
      ReflTransGen (Move d) a b := by
  obtain ⟨a,ha⟩ := realize (singular_path_survives hit 0 (Nat.zero_le _))
  have go (k : ℕ) (hk : k ≤ n) : ∃ b : State d,
      realizes b ((Dynamics.F d)^[k] u) ∧ ReflTransGen (Move d) a b := by
    induction k with
    | zero => exact ⟨a,ha,.refl⟩
    | succ k ih =>
      obtain ⟨b,hb,path⟩ := ih (by omega)
      obtain ⟨c,hc⟩ := realize (singular_path_survives hit _ hk)
      refine ⟨c,hc,.tail (.tail path (flip_move b)) (advance hb ?_)⟩
      rwa [Function.iterate_succ_apply'] at hc
  obtain ⟨b,hb,path⟩ := go n le_rfl
  exact ⟨a,b,ha,hb,path⟩

def site (p : State d) := (p.level,position d p)

theorem charge_in_component (d : Dynamics.System D) :
    ∃ g : ↥(Return.exceptional (Dynamics.F d) (Dynamics.exterior d) (Dynamics.singular d))
        ↪ Dynamics.TaggedInterior d, ∀ s, ∃ a b : State d,
        realizes a s.1 ∧ site b = (g s).1 ∧ ReflTransGen (Move d) a b ∧
        ∃ w : SlotMotion.W (label d) D.motion (support d) a b,
          w.place (label d) D.motion (position d a) = position d b := by
  obtain ⟨g,hg⟩ := Dynamics.anchored_exceptional d
  refine ⟨g,?_⟩
  intro s
  obtain ⟨n,_,hit,_,he⟩ := hg s
  obtain ⟨a,b,ha,hb,path⟩ := follow hit
  exact ⟨a,b,ha,(Prod.ext hb.1 hb.2.2).trans he.symm,path,project d path⟩

#print axioms follow
#print axioms charge_in_component
end RegularJordan.ActualSlots
