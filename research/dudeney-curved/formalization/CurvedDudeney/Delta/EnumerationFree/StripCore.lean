import CurvedDudeney.RoundFive

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open EnumerationFree
open scoped Classical BigOperators

/-- Number the connected components of any finite symmetric relation.
No choice of planar embedding or enumeration of candidate diagrams is used. -/
structure FiniteRelationClasses {X : Type} (R : X → X → Prop) where
  count : ℕ
  index : X → Fin count
  onto : Function.Surjective index
  exactClass : ∀ x y, index x = index y ↔ Relation.ReflTransGen R x y

theorem symmetric_path {X : Type} {R : X → X → Prop}
    (hs : ∀ ⦃a b : X⦄, R a b → R b a) {x y : X} (h : Relation.ReflTransGen R x y) :
    Relation.ReflTransGen R y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (hs h)).trans ih

def finiteRelationClasses {X : Type} [Fintype X] (R : X → X → Prop)
    (hs : ∀ ⦃a b : X⦄, R a b → R b a) : FiniteRelationClasses R := by
  classical
  let S : Setoid X :=
    ⟨Relation.ReflTransGen R, ⟨fun _ => .refl, symmetric_path hs, fun h h' => h.trans h'⟩⟩
  let Q := Quotient S
  let mk : X → Q := Quotient.mk S
  have hmk : Function.Surjective mk := by
    intro q
    induction q using Quotient.inductionOn with
    | _ a => exact ⟨a,rfl⟩
  letI : Fintype Q := Fintype.ofSurjective mk hmk
  let e := Fintype.equivFin Q
  refine ⟨Fintype.card Q, fun a => e (mk a), ?_, ?_⟩
  · intro i
    obtain ⟨a,ha⟩ := hmk (e.symm i)
    exact ⟨a,by change e (mk a)=i; rw [ha,Equiv.apply_symm_apply]⟩
  · intro a b
    exact ⟨fun h => Quotient.exact (e.injective h),
      fun h => congrArg e (Quotient.sound h)⟩

section ExteriorClasses
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  (E : ExteriorData S)

theorem endpointRelation_symmetric : ∀ ⦃i j : Fin (2*E.m)⦄,
    E.endpointRelation i j → E.endpointRelation j i := by
  intro i j h
  exact h.elim Or.inr Or.inl

/-- The actual pair-induced endpoint quotient, before the corner-boundary
identification. In particular equality of numerical coordinates is not used. -/
def actualEndpointQuotient : FiniteRelationClasses E.endpointRelation :=
  finiteRelationClasses E.endpointRelation (endpointRelation_symmetric E)

theorem actualEndpoint_partner (i : Fin (2*E.m)) (b : Bool) :
    (actualEndpointQuotient E).index (if b then E.next i else i) =
      (actualEndpointQuotient E).index (E.partnerVertex i b) := by
  apply ((actualEndpointQuotient E).exactClass _ _).2
  exact Relation.ReflTransGen.single (Or.inl ⟨i,b,rfl,rfl⟩)

end ExteriorClasses

section GroupLemmas

theorem wordAb_conjugate (t w : Word) : wordAb (t*w*t⁻¹)=wordAb w := by
  rw [wordAb_mul,wordAb_mul,wordAb_inv]
  abel

/-- Two coherently read annular boundaries with same-direction bridge
identification force zero abelianization in the torsion-free lattice. -/
theorem same_direction_boundary_zero (u v t : Word)
    (hv : v=t*u*t⁻¹) (hs : wordAb u+wordAb v=0) : wordAb u=0 := by
  apply wordAb_square_zero
  rw [wordAb_mul]
  rw [hv,wordAb_conjugate] at hs
  exact hs

theorem heis_conjugate_inverse_obstruction (u v t : Word)
    (hv : v=t*u⁻¹*t⁻¹) (hp : heis u*heis v=1) :
    (wordAb u).1*(wordAb t).2-(wordAb t).1*(wordAb u).2=0 := by
  have hc : heis (u*t*u⁻¹*t⁻¹)=1 := by
    have h := hp
    rw [hv] at h
    simpa only [map_mul,map_inv,mul_assoc] using h
  rw [word_heis_commutator] at hc
  exact congrArg Heisenberg.z hc

/-- The uniform-sign obstruction, once the integer character and the
coherent Heisenberg product have been obtained from the actual bands. -/
theorem uniform_bridge_zero (u v t : Word) (a b : ℤ)
    (hu : a*(wordAb u).1+b*(wordAb u).2=0)
    (ht : a*(wordAb t).1+b*(wordAb t).2≠0)
    (hv : v=t*u⁻¹*t⁻¹) (hp : heis u*heis v=1) :
    wordAb u=0 :=
  independent_bridge (wordAb u) (wordAb t) a b hu ht
    (heis_conjugate_inverse_obstruction u v t hv hp)

theorem wordAb_generator (i : Fin 2) :
    wordAb (FreeGroup.of i) = if i=0 then (1,0) else (0,1) := by
  unfold wordAb heis
  rw [FreeGroup.lift_apply_of]
  split <;> rfl

/-- Every homomorphism from the two-generator free group to an abelian
group factors through the integer coordinates already used by Heisenberg.
No presentation or commutator subgroup library is required. -/
theorem wordAb_abelian_image {G : Type} [CommGroup G] (f : Word →* G)
    (w : Word) :
    f w = (f (FreeGroup.of (0 : Fin 2)))^(wordAb w).1 *
      (f (FreeGroup.of (1 : Fin 2)))^(wordAb w).2 := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp [wordAb_one]
  · intro i
    rw [wordAb_generator]
    fin_cases i <;> simp
  · intro i ih
    rw [map_inv,wordAb_inv,ih]
    change (_ * _)⁻¹ =
      (f (FreeGroup.of (0 : Fin 2)))^(-(wordAb (FreeGroup.of i)).1) *
      (f (FreeGroup.of (1 : Fin 2)))^(-(wordAb (FreeGroup.of i)).2)
    simp [zpow_neg,mul_comm]
  · intro u v hu hv
    rw [map_mul,wordAb_mul,hu,hv]
    change _ =
      (f (FreeGroup.of (0 : Fin 2)))^((wordAb u).1+(wordAb v).1) *
      (f (FreeGroup.of (1 : Fin 2)))^((wordAb u).2+(wordAb v).2)
    rw [zpow_add,zpow_add]
    ac_rfl

theorem wordAb_zero_abelian_image {G : Type} [CommGroup G] (f : Word →* G)
    (w : Word) (h : wordAb w=0) : f w=1 := by
  rw [wordAb_abelian_image f w,h]
  simp

/-- Collinear abelianization vectors have commuting Heisenberg images.
The integer line may be nonprimitive. -/
theorem heis_commute_of_integer_line (u v : Word) (a b : ℤ)
    (hn : a≠0 ∨ b≠0)
    (hu : a*(wordAb u).1+b*(wordAb u).2=0)
    (hv : a*(wordAb v).1+b*(wordAb v).2=0) :
    Commute (heis u) (heis v) := by
  let d := (wordAb u).1*(wordAb v).2-(wordAb v).1*(wordAb u).2
  have ha : a*d=0 := by
    calc
      _ = (wordAb v).2*(a*(wordAb u).1+b*(wordAb u).2)-
          (wordAb u).2*(a*(wordAb v).1+b*(wordAb v).2) := by dsimp [d]; ring
      _ = 0 := by rw [hu,hv]; ring
  have hb : b*d=0 := by
    calc
      _ = (wordAb u).1*(a*(wordAb v).1+b*(wordAb v).2)-
          (wordAb v).1*(a*(wordAb u).1+b*(wordAb u).2) := by dsimp [d]; ring
      _ = 0 := by rw [hu,hv]; ring
  have hd : d=0 := hn.elim (fun h => (mul_eq_zero.mp ha).resolve_left h)
    (fun h => (mul_eq_zero.mp hb).resolve_left h)
  change heis u*heis v=heis v*heis u
  apply Heisenberg.ext
  · change (heis u).x+(heis v).x=(heis v).x+(heis u).x
    ring
  · change (heis u).y+(heis v).y=(heis v).y+(heis u).y
    ring
  · change (heis u).z+(heis v).z+(heis u).x*(heis v).y =
      (heis v).z+(heis u).z+(heis v).x*(heis u).y
    change (heis u).x*(heis v).y-(heis v).x*(heis u).y=0 at hd
    linarith only [hd]

/-- The uniform-sign contradiction in any abelian linear target, once
coherent cancellation in the Heisenberg image of N and the integer
character are supplied by the actual boundary paths. -/
theorem uniform_bridge_identity {G : Type} [CommGroup G] (f : Word →* G)
    (u v t : Word) (a b : ℤ)
    (hu : a*(wordAb u).1+b*(wordAb u).2=0)
    (ht : a*(wordAb t).1+b*(wordAb t).2≠0)
    (hv : v=t*u⁻¹*t⁻¹) (hp : heis u*heis v=1) :
    f u=1 :=
  wordAb_zero_abelian_image f u (uniform_bridge_zero u v t a b hu ht hv hp)

end GroupLemmas

section Exceptional
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E} {Q : EndpointClasses C}
  {B : StripWords Q} (H : HolonomyData B)

/-- At the middle count a nonidentity endpoint word forces exactly one
complementary annulus and no Möbius complement. Invisible rank-one
corner components are not excluded. -/
theorem middle_annulus_count (hc : Q.c+2=E.m)
    (hn : ¬ IdentityHolonomy H) : B.blocks.annuli=1 ∧ B.blocks.mobius=0 := by
  classical
  unfold IdentityHolonomy at hn
  push Not at hn
  obtain ⟨q,hq⟩ := hn
  obtain ⟨r,hr,hblock,hkind,hcorner,hrank,hnr,horder⟩ := H.nonidentityAnnulus q hq
  obtain ⟨a,_⟩ := (B.annulusExact _).1 hkind
  have hap := a.isLt
  exact unique_annulus E.m Q.c B.blocks.annuli B.blocks.mobius
    (strip_relation B.blocks) hc (by omega)

/-- Any two annular boundary classes belong to the same block when
there is only one complementary annulus. -/
theorem unique_annular_block (ha : B.blocks.annuli=1)
    {q r : Fin Q.c}
    (hq : B.blocks.kind (B.blocks.boundaryBlock q)=.annulus)
    (hr : B.blocks.kind (B.blocks.boundaryBlock r)=.annulus) :
    B.blocks.boundaryBlock q=B.blocks.boundaryBlock r := by
  obtain ⟨i,hi⟩ := (B.annulusExact _).1 hq
  obtain ⟨j,hj⟩ := (B.annulusExact _).1 hr
  have hij : i=j := by
    apply Fin.ext
    have hi' := i.isLt
    have hj' := j.isLt
    omega
  exact hi.symm.trans (hij ▸ hj)

theorem annular_boundary_pair {q r : Fin Q.c}
    (hne : q≠r)
    (hblock : B.blocks.boundaryBlock r=B.blocks.boundaryBlock q)
    (hkind : B.blocks.kind (B.blocks.boundaryBlock q)=.annulus) :
    ∀ s, B.blocks.boundaryBlock s=B.blocks.boundaryBlock q ↔ s=q ∨ s=r := by
  classical
  let U := Finset.univ.filter (fun s : Fin Q.c =>
    B.blocks.boundaryBlock s=B.blocks.boundaryBlock q)
  have hcard : U.card=2 := by
    simpa [U,hkind] using B.blocks.boundaryCount (B.blocks.boundaryBlock q)
  have hsub : ({q,r} : Finset (Fin Q.c)) ⊆ U := by
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · simp [U]
    · simp [U,hblock]
  have heq : ({q,r} : Finset (Fin Q.c))=U :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hne,hcard])
  intro s
  have hs : s∈U ↔ s=q ∨ s=r := by rw [← heq]; simp
  simpa [U] using hs

/-- Exact support of nonidentity endpoint holonomy and the tree property
of every other visible class, without using rotation-order classification. -/
theorem middle_exceptional_pair (hc : Q.c+2=E.m) (hn : ¬ IdentityHolonomy H) :
    ∃ q r : Fin Q.c, q≠r ∧ Q.classCorner q=Q.classCorner r ∧
      C.rank (Q.classCorner q)=1 ∧
      (∀ s, H.linear (B.boundaryWord s)≠1 ↔ s=q ∨ s=r) ∧
      (∀ s, s≠q → s≠r → C.rank (Q.classCorner s)=0) ∧
      (∀ n : ℕ, (H.linear (B.boundaryWord q))^n=1 ↔
        (H.linear (B.boundaryWord r))^n=1) := by
  classical
  obtain ⟨ha,hb⟩ := middle_annulus_count H hc hn
  unfold IdentityHolonomy at hn
  push Not at hn
  obtain ⟨q,hq⟩ := hn
  obtain ⟨r,hr,hblock,hkind,hcorner,hrank,hnr,horder⟩ := H.nonidentityAnnulus q hq
  have hp := annular_boundary_pair (B := B) hr.symm hblock hkind
  refine ⟨q,r,hr.symm,hcorner.symm,hrank,?_,?_,horder⟩
  · intro s
    constructor
    · intro hs
      obtain ⟨_,_,_,hsk,_,_,_,_⟩ := H.nonidentityAnnulus s hs
      exact (hp s).1 (unique_annular_block (B := B) ha hsk hkind)
    · rintro (rfl | rfl)
      · exact hq
      · exact hnr
  · intro s hsq hsr
    have hnot : B.blocks.kind (B.blocks.boundaryBlock s)≠.annulus := by
      intro hs
      exact ((hp s).1 (unique_annular_block (B := B) ha hs hkind)).elim hsq hsr
    have hm : B.blocks.kind (B.blocks.boundaryBlock s)≠.mobius := by
      intro hs
      obtain ⟨i,_⟩ := (B.mobiusExact _).1 hs
      have hi := i.isLt
      omega
    apply (B.blocks.diskTree s).1
    cases hk : B.blocks.kind (B.blocks.boundaryBlock s)
    · rfl
    · exact (hnot hk).elim
    · exact (hm hk).elim

end Exceptional
end CurvedDudeney.Delta
