import CurvedJ3.PhysicalBandFibers

/-! # Incidence of trim endpoints on both placements

One endpoint of one visit gives exactly one marked occurrence at each
level. The seam involution has singleton fibers over the outer rim
and pairs over internal cuts. Coordinates here are actual plane points.
-/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics.Flags
open CurvedDudeney Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

def time (b : Band d) (e : Bool) := if e then b.hi else b.lo
theorem inside (b : Band d) (e : Bool) : time b e ∈ b.1.1 := by
  apply b.trim.2
  cases e
  · exact left_mem_Icc.mpr b.trim.1.le
  · exact right_mem_Icc.mpr b.trim.1.le

def key (z : Visit d × Bool) := (z.1.owner,z.1.coord (time z.1.1 z.2))

theorem key_injective (d : System D) : Injective (key (d := d)) := by
  rintro ⟨v,e⟩ ⟨w,f⟩ h
  obtain ⟨eq,ht⟩ := v.identify w (inside v.1 e) (inside w.1 f) h
  subst w
  cases e <;> cases f
  · rfl
  · exact (v.1.trim.1.ne ht).elim
  · exact (v.1.trim.1.ne' ht).elim
  · rfl

theorem at_tag (z : Visit d × Bool) (b : Bool) :
    ∃ u : State d, u.1.1 = b ∧ intrinsic d u = key z := by
  obtain ⟨x,_,_,_,_,he⟩ := z.1.actual (inside z.1.1 z.2)
  let u := (F d)^[z.1.2.val] x
  by_cases h : u.1.1 = b
  · exact ⟨u,h,he⟩
  refine ⟨congruence d u,?_,(intrinsic_congruence d u).trans he⟩
  have ht : (congruence d u).1.1 = !u.1.1 := by
    generalize u = a
    obtain ⟨⟨c,i,p⟩,hp⟩ := a
    cases c <;> rfl
  rw [ht]
  cases hu : u.1.1 <;> cases b <;> first | rfl | exact (h hu).elim

def Occ (d : System D) (b : Bool) :=
  {u : State d // u.1.1 = b ∧ intrinsic d u ∈ range (key (d := d))}

def occurrences (d : System D) (b : Bool) : (Visit d × Bool) ≃ Occ d b := by
  let f (z : Visit d × Bool) : Occ d b :=
    ⟨(at_tag z b).choose,(at_tag z b).choose_spec.1,⟨z,(at_tag z b).choose_spec.2.symm⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro z w he
    exact key_injective d ((at_tag z b).choose_spec.2.symm.trans
      ((congrArg (fun a : Occ d b => intrinsic d a.1) he).trans (at_tag w b).choose_spec.2))
  · rintro ⟨u,ht,z,hz⟩
    exact ⟨z,Subtype.ext (intrinsic_same_tag d _ _ ((at_tag z b).choose_spec.1.trans ht.symm)
      ((at_tag z b).choose_spec.2.trans hz))⟩

instance occFinite (d : System D) (b : Bool) : Finite (Occ d b) :=
  Finite.of_injective _ (occurrences d b).symm.injective

variable {b : Bool}

theorem seam_step (a : Occ d b) :
    intrinsic d (seam d a.1) ∈ range (key (d := d)) ∧ a.1 ∉ singular d := by
  obtain ⟨⟨v,e⟩,he⟩ := a.2.2
  have h : v.1.crosses (time v.1 e) a.1 := ⟨v.2,he.symm⟩
  obtain ⟨⟨j,hj⟩,hn⟩ := v.1.at_seam (inside _ _) _ h
  exact ⟨⟨(⟨v.1,j⟩,e),hj.symm⟩,hn⟩

def mate (a : Occ d b) : Occ d b :=
  ⟨seam d a.1,a.2.1,(seam_step a).1⟩

theorem mate_twice : Involutive (mate (d := d) (b := b)) :=
  fun a => Subtype.ext (seam_involutive d a.1)

def pos (a : Occ d b) : Plane := a.1.1.2.2

theorem fixed (a : Occ d b) : mate a = a ↔ pos a ∈ frontier (host X Y b) := by
  have h : a.1 ∈ exterior d ↔ pos a ∈ frontier (host X Y b) := by
    change pos a ∈ frontier (host X Y a.1.1.1) ↔ _
    rw [a.2.1]
  rw [← h]
  constructor
  · intro eq
    exact ((fixed_iff_terminal d a.1).mp (congrArg Subtype.val eq)).resolve_right (seam_step a).2
  · exact fun hx => Subtype.ext ((fixed_iff_terminal d a.1).mpr (Or.inl hx))

theorem location (a c : Occ d b) : pos a = pos c ↔ a = c ∨ mate a = c := by
  constructor
  · intro h
    let i := a.1.1.2.1
    let j := c.1.1.2.1
    have tg : a.1.1.1 = c.1.1.1 := a.2.1.trans c.2.1.symm
    by_cases eq : i = j
    · exact Or.inl (Subtype.ext (Subtype.ext (Prod.ext tg (Prod.ext eq h))))
    let H := partition D a.1.1.1
    have hi : pos a ∈ piece D a.1.1.1 i :=
      (H.closed i).closure_eq.le (frontier_subset_closure (state_frontier d a.1))
    have hj : pos a ∈ piece D a.1.1.1 j := by
      rw [h,tg]
      exact ((partition D _).closed j).closure_eq.le (frontier_subset_closure (state_frontier d c.1))
    have hn : pos a ∉ Physical.sites (d.cuts a.1.1.1) := (seam_step a).2
    have ha : ordinary d a.1.1.1 (pos a) := by
      refine ⟨?_,hn⟩
      by_contra out
      have rim : pos a ∈ frontier (host X Y a.1.1.1) :=
        ⟨subset_closure (H.subset_host i hi),out⟩
      exact hn (Finset.mem_union_left _ ((Physical.mem_rimSites H _ _).mpr
        ⟨rim,Physical.two_le_owners eq hi hj⟩))
    have rel : mateRel d a.1.1.1 (pos a) i j := by
      rw [mateRel,if_pos ha]
      exact ⟨eq,hi,hj⟩
    have e := (mate_exists d a.1).unique (seam_spec d a.1) rel
    exact Or.inr (Subtype.ext (Subtype.ext (Prod.ext tg (Prod.ext e h))))
  · rintro (rfl|rfl) <;> rfl

#print axioms occurrences
#print axioms fixed
#print axioms location

end RegularPolygonJordan.Dynamics.Flags
