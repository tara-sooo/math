import CurvedDudeney.Delta.EnumerationFree.CoherentCircuits

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open EnumerationFree
open scoped Classical BigOperators

section CommutingBoundary
variable {J G K : Type} [Group G] [Fintype K]

/-- A pairwise commuting free-generator image is a commutative subgroup
of the original group, without imposing commutativity on that group. -/
@[reducible] def commutingFreeImage (f : FreeGroup J →* G)
    (h : ∀ i j, Commute (f (FreeGroup.of i)) (f (FreeGroup.of j))) :
    CommGroup f.range :=
  { (inferInstance : Group f.range) with
    mul_comm := by
      intro u v
      apply Subtype.ext
      obtain ⟨x,hx⟩ := MonoidHom.mem_range.mp u.property
      obtain ⟨y,hy⟩ := MonoidHom.mem_range.mp v.property
      change u.val*v.val=v.val*u.val
      rw [← hx,← hy]
      exact (freeGroup_image_commute f h x y).eq }

/-- When all but two boundary images are trivial, cancellation in the
source free group's abelianization forces those two images to cancel
even in a noncommutative ambient group. -/
theorem commuting_boundary_pair (f : FreeGroup J →* G)
    (h : ∀ i j, Commute (f (FreeGroup.of i)) (f (FreeGroup.of j)))
    (w : K → FreeGroup J) (hab : (∏ k, Abelianization.of (w k))=1)
    (q r : K) (hne : q≠r)
    (hother : ∀ k, k≠q → k≠r → f (w k)=1) :
    f (w q)*f (w r)=1 := by
  letI : CommGroup f.range := commutingFreeImage f h
  have hp : (∏ k, f.rangeRestrict (w k))=1 := by
    have he := congrArg (Abelianization.lift f.rangeRestrict) hab
    simp only [map_prod,Abelianization.lift_apply_of,map_one] at he
    exact he
  have hs : ∀ k, k≠q ∧ k≠r → f.rangeRestrict (w k)=1 := by
    intro k hk
    apply Subtype.ext
    exact hother k hk.1 hk.2
  rw [Fintype.prod_eq_mul q r hne hs] at hp
  exact congrArg Subtype.val hp

end CommutingBoundary

section IntegerLine
variable {J : Type}

/-- An integer character killing every free generator image kills every
word in the source free group. -/
theorem freeGroup_integer_line (f : FreeGroup J →* Word) (a b : ℤ)
    (h : ∀ j, a*(wordAb (f (FreeGroup.of j))).1+b*(wordAb (f (FreeGroup.of j))).2=0)
    (w : FreeGroup J) :
    a*(wordAb (f w)).1+b*(wordAb (f w)).2=0 := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp [wordAb_one]
  · exact h
  · intro j hj
    rw [map_inv,wordAb_inv]
    change a*(-(wordAb (f (FreeGroup.of j))).1)+b*(-(wordAb (f (FreeGroup.of j))).2)=0
    linarith only [hj]
  · intro u v hu hv
    rw [map_mul,wordAb_mul]
    change a*((wordAb (f u)).1+(wordAb (f v)).1)+
      b*((wordAb (f u)).2+(wordAb (f v)).2)=0
    linarith only [hu,hv]

end IntegerLine

section Actual
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W} (E : ExteriorData S)

def coherentAmbientWord (a : Fin (2*E.m)) (q : Fin (actualEndpointQuotient E).count) : Word :=
  nEvaluation E a (coherentNWord E a q)

/-- The Heisenberg central coordinate is handled by cancellation in
the intrinsic abelianization, not by cancelling only ambient wordAb. -/
theorem coherentHeis_pair (a : Fin (2*E.m))
    (hor : ∀ i, E.reverseEnds i=true) (A B : ℤ) (hn : A≠0 ∨ B≠0)
    (hline : ∀ j : NGenerator E a,
      A*(wordAb (nEvaluation E a (FreeGroup.of j))).1+
      B*(wordAb (nEvaluation E a (FreeGroup.of j))).2=0)
    (q r : Fin (actualEndpointQuotient E).count) (hne : q≠r)
    (hother : ∀ k, k≠q → k≠r → coherentAmbientWord E a k=1) :
    heis (coherentAmbientWord E a q)*heis (coherentAmbientWord E a r)=1 := by
  let f := heis.comp (nEvaluation E a)
  have hcomm (i j : NGenerator E a) :
      Commute (f (FreeGroup.of i)) (f (FreeGroup.of j)) :=
    heis_commute_of_integer_line _ _ A B hn (hline i) (hline j)
  apply commuting_boundary_pair f hcomm (coherentNWord E a)
    (coherentNWord_product_ab E hor a) q r hne
  intro k hk hr
  change heis (coherentAmbientWord E a k)=1
  rw [hother k hk hr,map_one]

/-- Section 7.5, orientation-preserving annular bridge obstruction.
The remaining geometric inputs are the actual disk words and inverse
boundary conjugacy, and the off-line bridge character. -/
theorem coherent_uniform_bridge_zero (a : Fin (2*E.m))
    (hor : ∀ i, E.reverseEnds i=true) (A B : ℤ) (hn : A≠0 ∨ B≠0)
    (hline : ∀ j : NGenerator E a,
      A*(wordAb (nEvaluation E a (FreeGroup.of j))).1+
      B*(wordAb (nEvaluation E a (FreeGroup.of j))).2=0)
    (q r : Fin (actualEndpointQuotient E).count) (hne : q≠r)
    (hother : ∀ k, k≠q → k≠r → coherentAmbientWord E a k=1)
    (t : Word) (ht : A*(wordAb t).1+B*(wordAb t).2≠0)
    (hv : coherentAmbientWord E a r=t*(coherentAmbientWord E a q)⁻¹*t⁻¹) :
    wordAb (coherentAmbientWord E a q)=0 := by
  exact uniform_bridge_zero _ _ t A B
    (freeGroup_integer_line (nEvaluation E a) A B hline (coherentNWord E a q))
    ht hv (coherentHeis_pair E a hor A B hn hline q r hne hother)

end Actual
end CurvedDudeney.Delta
