import RegularJordan.ActualHorizontalEuler
import RegularJordan.ActualCapFull
/-! Every original open rim root costs one genuine local unit, every
interior triple costs another disjoint unit, and the two-sided set of
added roots injects into those triples. Thus the number of flat gaps
never exceeds the combined real resource, even in a component with tips. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set CurvedDudeney RegularPolygonJordan Horizontal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : Dynamics.System D}

private theorem positive_resource {X : Set Plane} {P : Fin 3 → Set Plane} (h : Physical.Partition X P)
    (T : TwoCuts X P) {x : Plane} (hx : x∈Physical.sites T) : 1≤resource T x := by
  rcases Finset.mem_union.mp hx with hr|hi
  · have hh := (Physical.mem_rimSites h T x).mp hr
    rw [resource,if_pos hh.1]; omega
  · have hh := ((Physical.mem_innerSites h T x).mp hi).1
    have notRim : x∉frontier X := fun r => r.2 hh
    simp [resource,notRim,hi]

theorem root_triple_budget (m : Bool → Finset Plane) (p : Pieces d) (b : Bool) :
    (Nat.card (Cap.OpenRoot m p b):ℤ) + Nat.card (Triple p b) ≤ localRes p b := by
  classical
  let T := d.cuts b
  let H := Dynamics.partition D b
  let Z := (Physical.sites T).filter (fun x => x∈level p b)
  let R := Cap.OpenRoot m p b
  let I := Triple p b
  let a (r : R) : ↥Z := ⟨r.val.val,Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ r.property.2,r.val.property.2⟩⟩
  let c (i : I) : ↥Z := ⟨i.val.val,Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ i.val.property,i.property⟩⟩
  have sep (r : R) (i : I) : a r≠c i := by
    intro eq
    have ex : r.val.val=i.val.val := congrArg (fun z : ↥Z => z.val) eq
    have rim := ((Physical.mem_rimSites H T _).mp r.2.2).1
    exact rim.2 (ex ▸ ((Physical.mem_innerSites H T _).mp i.1.2).1)
  let f : R⊕I → ↥Z := Sum.elim a c
  have inject : Function.Injective f := by
    rintro (r|i) (s|j) eq
    · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (congrArg (fun z : ↥Z => z.val) eq)))
    · exact (sep r j eq).elim
    · exact (sep s i eq.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext (congrArg (fun z : ↥Z => z.val) eq)))
  letI : Finite R := Finite.of_injective a (fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun z : ↥Z => z.val) eq)))
  letI := Fintype.ofFinite R
  letI := Fintype.ofFinite I
  have count := Nat.card_le_card_of_injective f inject
  change Nat.card (R⊕I)≤Nat.card ↥Z at count
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_coe] at count
  have claim : (Nat.card R:ℤ)+Nat.card I ≤ Z.card := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]; exact_mod_cast count
  refine claim.trans ?_
  have ge := Finset.sum_le_sum (s:=Z) (fun x hx =>
    (show (1:ℤ)≤resource T x by exact_mod_cast positive_resource H T (Finset.mem_filter.mp hx).1))
  simpa only [localRes,Z,T,Finset.sum_const,nsmul_eq_mul,mul_one] using ge

theorem flat_budget (m : Bool → Finset Plane) (p : Pieces d) :
    (Nat.card (Cap.OpenRoot m p false):ℤ) + Nat.card (Cap.LocalCut p false) +
      (Nat.card (Cap.OpenRoot m p true) + Nat.card (Cap.LocalCut p true) : ℤ) ≤
      localRes p false+localRes p true := by
  have cuts : (Nat.card (Cap.LocalCut p false):ℤ)+Nat.card (Cap.LocalCut p true) ≤
      Nat.card (Triple p false)+Nat.card (Triple p true) := by
    exact_mod_cast Cap.local_added_bound p
  linarith only [cuts,root_triple_budget m p false,root_triple_budget m p true]

#print axioms flat_budget
end RegularJordan.ActualSlots.HLevel
