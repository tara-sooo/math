import RegularJordan.ActualMotion
import CurvedJ3.PhysicalFlagCount

/-! # The two ends of each actual residual rectangle

Index the surviving arcs by the same slots used for legal walks. Map each
end to the unique visit end at the very same point of the *same* owner.
The match is independent of the placement and excludes intact circles.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Rect
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics MiddleSlots Set Function
open scoped Classical

variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
abbrev R (d : System D) := {p : Pieces d // Nonempty (Index d p.1)}

def arc (v : R d) : Arc := (((parts d v.1.1).cut v.2).2 v.1.2).choose

theorem spec (v : R d) :
    support d v.1 = (arc v).carrier ∧
    (arc v).start ∈ marks (l d v.1.1) (r d v.1.1) ∧
    (arc v).finish ∈ marks (l d v.1.1) (r d v.1.1) ∧
    Disjoint (Beta.arcOpen (arc v)) (marks (l d v.1.1) (r d v.1.1)) :=
  (((parts d v.1.1).cut v.2).2 v.1.2).choose_spec

def tip (a : R d × Bool) := if a.2 then (arc a.1).finish else (arc a.1).start
def key (a : R d × Bool) := (a.1.1.1,tip a)

theorem tip_mem (a : R d × Bool) : tip a ∈ support d a.1.1 := by
  rw [(spec a.1).1]
  unfold tip
  split
  · exact Alpha.arc_finish_mem _
  · exact Alpha.arc_start_mem _

theorem key_injective (d : System D) : Injective (key (d := d)) := by
  rintro ⟨⟨⟨i,j⟩,hi⟩,b⟩ ⟨⟨⟨k,m⟩,hk⟩,c⟩ h
  have e : i = k := congrArg Prod.fst h
  subst k
  have he := congrArg Prod.snd h
  have eq : j = m := by
    by_contra ne
    apply disjoint_left.mp ((parts d i).apart j m ne)
      (tip_mem (d := d) (⟨⟨i,j⟩,hi⟩,b))
    change tip (d := d) (⟨⟨i,j⟩,hi⟩,b) = tip (d := d) (⟨⟨i,m⟩,hk⟩,c) at he
    rw [he]
    exact tip_mem (d := d) (⟨⟨i,m⟩,hk⟩,c)
  subst m
  have ne := Alpha.arc_start_ne_finish (arc (d := d) ⟨⟨i,j⟩,hi⟩)
  cases b <;> cases c
  · rfl
  · exact (ne he).elim
  · exact (ne he.symm).elim
  · rfl

theorem marked_remains {i : Fin 3} {x : Plane} (h : x ∈ marks (l d i) (r d i)) :
    x ∈ remaining d i := by
  obtain ⟨am,_,sub,apart⟩ := Visit.family d i
  obtain ⟨j,hj⟩ := marks_spec.mp h
  refine ⟨sub j ?_,?_⟩
  · exact hj.elim (fun e => e ▸ (am j).left_mem) (fun e => e ▸ (am j).right_mem)
  · intro bad
    obtain ⟨k,hk⟩ := mem_iUnion.mp bad
    exact disjoint_left.mp (open_middle_unmarked am apart k) hk h

theorem actual (a : R d × Bool) : ∃ z : Visit d × Bool, Flags.key z = key a := by
  have hm : tip a ∈ marks (l d a.1.1.1) (r d a.1.1.1) := by
    unfold tip
    split
    · exact (spec a.1).2.2.1
    · exact (spec a.1).2.1
  obtain ⟨j,h|h⟩ := marks_spec.mp hm
  · exact ⟨(j.1,false),Prod.ext j.2 h.symm⟩
  · exact ⟨(j.1,true),Prod.ext j.2 h.symm⟩

theorem reaches (z : Visit d × Bool) : ∃ a : R d × Bool, key a = Flags.key z := by
  let i := z.1.owner
  let j : Index d i := ⟨z.1,rfl⟩
  let x := (Flags.key z).2
  have hm : x ∈ marks (l d i) (r d i) := by
    refine marks_spec.mpr ⟨j,?_⟩
    rcases z with ⟨v,b⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨m,hx,_⟩ := (unique_piece d i x).mp (marked_remains hm)
  let v : R d := ⟨⟨i,m⟩,⟨j⟩⟩
  have hh : x = (arc v).start ∨ x = (arc v).finish := by
    by_contra bad
    exact disjoint_left.mp (spec v).2.2.2 ⟨(spec v).1.le hx,bad⟩ hm
  rcases hh with h|h
  · exact ⟨(v,false),Prod.ext rfl h.symm⟩
  · exact ⟨(v,true),Prod.ext rfl h.symm⟩

def matching (d : System D) : (R d × Bool) ≃ (Visit d × Bool) := by
  let f (a : R d × Bool) := (actual a).choose
  have eq (a : R d × Bool) : Flags.key (f a) = key a := (actual a).choose_spec
  apply Equiv.ofBijective f
  constructor
  · intro a c h
    exact key_injective d ((eq a).symm.trans ((congrArg Flags.key h).trans (eq c)))
  · intro z
    obtain ⟨a,ha⟩ := reaches z
    exact ⟨a,Flags.key_injective d ((eq a).trans ha)⟩

def occurrences (d : System D) (b : Bool) : (R d × Bool) ≃ Flags.Occ d b :=
  (matching d).trans (Flags.occurrences d b)

theorem exact_key (b : Bool) (a : R d × Bool) :
    intrinsic d (occurrences d b a).1 = key a :=
  (Flags.at_tag (matching d a) b).choose_spec.2.trans (actual a).choose_spec

def point (b : Bool) (a : R d × Bool) : ActualSlots.State d :=
  ⟨b,a.1.1,tip a,tip_mem a⟩

theorem exact_pos (b : Bool) (a : R d × Bool) :
    Flags.pos (occurrences d b a) = position d (point b a) := by
  let u := occurrences d b a
  have h : intrinsic d u.1 = key a := exact_key b a
  rw [intrinsic_formula,u.2.1] at h
  have hi : u.1.1.2.1 = a.1.1.1 := congrArg Prod.fst h
  have hx : pull D b u.1.1.2.1 (Flags.pos u) = tip a := congrArg Prod.snd h
  rw [hi] at hx
  cases b
  · exact hx
  · exact ((D.motion a.1.1.1).apply_symm_apply (Flags.pos u)).symm.trans
      (congrArg (D.motion a.1.1.1) hx)

#print axioms matching
#print axioms exact_key
#print axioms exact_pos
end RegularJordan.ActualSlots.Rect
