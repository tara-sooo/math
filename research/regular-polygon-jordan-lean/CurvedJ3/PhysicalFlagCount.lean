import CurvedJ3.PhysicalFlags

/-! # Endpoint bijection for the horizontal Euler count

Split a finite family into the actual rim locations and two occurrences
of each internal location. The map and its inverse respect positions.
No ratio of cardinalities is used to construct the equivalence.
-/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics.Flags
open Set Function CurvedDudeney
open scoped Classical

section Split
variable {A P : Type*} (p : A → P) (rim : Set P)

abbrev Inner := {x : range p // x.val ∉ rim}
abbrev Outer := {x : range p // x.val ∈ rim}
abbrev Sheets := (Inner p rim × Bool) ⊕ Outer p rim

def base : Sheets p rim → P
  | .inl (x,_) => x.1.1
  | .inr x => x.1.1

theorem split_locations (s : A → A) (fix : ∀ a, s a = a ↔ p a ∈ rim)
    (fiber : ∀ a c, p a = p c ↔ a = c ∨ s a = c) :
    ∃ e : A ≃ Sheets p rim, ∀ a, base p rim (e a) = p a := by
  let pick (x : range p) := x.2.choose
  have rep (x : range p) : p (pick x) = x.val := x.2.choose_spec
  let read : Sheets p rim → A := Sum.elim
    (fun z => if z.2 then s (pick z.1.val) else pick z.1.val)
    (fun z => pick z.val)
  have loc (v : Sheets p rim) : p (read v) = base p rim v := by
    rcases v with ⟨x,b⟩|x
    · cases b
      · exact rep x.1
      · exact ((fiber (pick x.1) (s (pick x.1))).mpr (Or.inr rfl)).symm.trans (rep x.1)
    · exact rep x.1
  have inj : Injective read := by
    intro u v h
    have eq := (loc u).symm.trans ((congrArg p h).trans (loc v))
    rcases u with ⟨x,b⟩|x <;> rcases v with ⟨y,c⟩|y
    · have he : x = y := Subtype.ext (Subtype.ext eq)
      subst y
      have ne : s (pick x.1) ≠ pick x.1 := fun hn => x.2 ((rep x.1) ▸ (fix _).mp hn)
      cases b <;> cases c
      · rfl
      · exact (ne h.symm).elim
      · exact (ne h).elim
      · rfl
    · change x.1.1 = y.1.1 at eq
      exact (x.2 (by rw [eq]; exact y.2)).elim
    · change x.1.1 = y.1.1 at eq
      exact (y.2 (by rw [← eq]; exact x.2)).elim
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext eq))
  have onto : Surjective read := by
    intro a
    let x : range p := ⟨p a,a,rfl⟩
    have hh := (fiber (pick x) a).mp (rep x)
    by_cases h : x.val ∈ rim
    · have fx : s (pick x) = pick x := (fix _).mpr (by rw [rep]; exact h)
      exact ⟨.inr ⟨x,h⟩,hh.elim id (fun e => fx.symm.trans e)⟩
    · rcases hh with direct|other
      · exact ⟨.inl (⟨x,h⟩,false),direct⟩
      · exact ⟨.inl (⟨x,h⟩,true),other⟩
  let E := Equiv.ofBijective read ⟨inj,onto⟩
  refine ⟨E.symm,fun a => ?_⟩
  exact (loc (E.symm a)).symm.trans (congrArg p (E.apply_symm_apply a))

end Split

variable {X Y : Set Plane} {D : Dissection X Y 3}

/-- Level incidence, before restricting to a component. The first
coordinate on the left identifies a visit; the second is the trim end. -/
theorem level_ends (d : System D) (b : Bool) :
    let p := pos (d := d) (b := b)
    let rim := frontier (host X Y b)
    ∃ e : (Visit d × Bool) ≃ ((Inner p rim × Bool) ⊕ Outer p rim),
      ∀ z, base p rim (e z) = p (occurrences d b z) := by
  obtain ⟨f,hf⟩ := split_locations (pos (d := d) (b := b)) (frontier (host X Y b)) mate fixed location
  exact ⟨(occurrences d b).trans f,fun z => hf (occurrences d b z)⟩

#print axioms level_ends
end RegularPolygonJordan.Dynamics.Flags
