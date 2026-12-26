import CurvedJ3.StarOrder
import RegularJordan.CyclicOrbit

/-! Enumerate all boundary walks with one orientation **per component**.
Summing the two opposite readings of a boundary would use every band
twice and prove a useless tautological parity. Here the sum of the true
least periods counts each selected band side, or gap, exactly once. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.BoundaryCensus
open CurvedJ3 Equiv Function
variable {A T : Type*} [Finite A] (a b : Perm A)

abbrev Component := Quotient (Relation.EqvGen.setoid (fun i j : A => j=a i ∨ j=b i))
def cls (x : A) : Component a b := Quotient.mk _ x
abbrev Period (c : Component a b) := Fin (minimalPeriod (⇑(a*b)) c.out)
abbrev Read := (c : Component a b) × Period a b c
def atFlag (h : Read a b) : A := ((a*b : Perm A)^[h.2.val]) h.1.out

omit [Finite A] in
theorem class_a (x : A) : cls a b x=cls a b (a x) :=
  Quotient.sound (.rel _ _ (Or.inl rfl))
omit [Finite A] in
theorem class_b (x : A) : cls a b x=cls a b (b x) :=
  Quotient.sound (.rel _ _ (Or.inr rfl))

theorem class_cycle {x y : A} (h : (a*b).SameCycle x y) : cls a b x=cls a b y := by
  have it (k : ℕ) : cls a b x = cls a b (((a*b : Perm A)^[k]) x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      exact ih.trans ((class_b a b _).trans (class_a a b _))
  obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
  rw [← hn,← Perm.iterate_eq_pow]
  exact it n

theorem at_orbit (h : Read a b) : (a*b).SameCycle h.1.out (atFlag a b h) :=
  (CyclicOrbit.index (a*b) h.1.out h.2).property

theorem at_class (h : Read a b) : cls a b (atFlag a b h)=h.1 :=
  (class_cycle a b (at_orbit a b h)).symm.trans (Quotient.out_eq h.1)

theorem at_injective : Injective (atFlag a b) := by
  rintro ⟨c,i⟩ ⟨d,j⟩ h
  have eq : c=d := (at_class a b ⟨c,i⟩).symm.trans ((congrArg (cls a b) h).trans (at_class a b ⟨d,j⟩))
  subst d
  have ij : i=j := (CyclicOrbit.index (a*b) c.out).injective (Subtype.ext h)
  subst j; rfl

private theorem all_fibers (s : Perm A) (p : A → T) (fib : StarOrder.Fiber p s)
    (comp : ∀ y,cls a b y=cls a b (s y))
    (chooseOne : ∀ c : Component a b, ∀ y : A, cls a b y=c →
      (a*b).SameCycle c.out y ∨ (a*b).SameCycle c.out (s y))
    (opposite : ∀ y,¬(a*b).SameCycle y (s y)) :
    Bijective (fun h : Read a b => p (atFlag a b h)) := by
  constructor
  · intro h k eq
    rcases fib.partners eq with direct|flipped
    · exact at_injective a b direct.symm
    · have same : h.1=k.1 := (at_class a b h).symm.trans
        ((comp _).trans ((congrArg (cls a b) flipped.symm).trans (at_class a b k)))
      have t : (a*b).SameCycle h.1.out (atFlag a b k) := same ▸ at_orbit a b k
      exact (opposite (atFlag a b h) ((at_orbit a b h).symm.trans (flipped ▸ t))).elim
  · intro z
    obtain ⟨y,hy⟩ := fib.onto z
    let c := cls a b y
    have read (v : A) (hv : (a*b).SameCycle c.out v) : ∃ h : Read a b,atFlag a b h=v := by
      let e := CyclicOrbit.index (a*b) c.out
      exact ⟨⟨c,e.symm ⟨v,hv⟩⟩,congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)⟩
    rcases chooseOne c y rfl with left|right
    · obtain ⟨h,ha⟩ := read y left
      exact ⟨h,(congrArg p ha).trans hy⟩
    · obtain ⟨h,ha⟩ := read (s y) right
      exact ⟨h,(congrArg p ha).trans ((fib.stay y).trans hy)⟩

omit [Finite A] in
private theorem oriented (ia : Involutive a) (ib : Involutive b) (c : Component a b) (y : A) (e : cls a b y=c) :
    (a*b).SameCycle c.out y ∨ (a*b).SameCycle c.out (a y) :=
  StarOrient.orient_from_path a b ia ib _ _ (Quotient.exact ((Quotient.out_eq c).trans e.symm))

omit [Finite A] in
private theorem across (ib : Involutive b) (x y : A) : (a*b).SameCycle x (b y) ↔ (a*b).SameCycle x (a y) := by
  rw [←Perm.sameCycle_apply_right (f:=a*b) (x:=x) (y:=b y)]
  change (a*b).SameCycle x (a (b (b y))) ↔ _
  rw [ib y]

variable (ia : Involutive a) (ib : Involutive b) (fa : ∀ y, a y≠y) (fb : ∀ y, b y≠y)

def gapEnumeration (p : A → T) (f : StarOrder.Fiber p a) : Read a b ≃ T :=
  Equiv.ofBijective _ (all_fibers a b a p f (class_a a b) (oriented a b ia ib)
    (StarOrient.opposite a b ia ib fa fb))

def bandEnumeration (p : A → T) (f : StarOrder.Fiber p b) : Read a b ≃ T :=
  Equiv.ofBijective _ (all_fibers a b b p f (class_b a b)
    (fun c y e => (oriented a b ia ib c y e).imp_right (across a b ib c.out y).mpr)
    (fun y h => StarOrient.opposite a b ia ib fa fb y ((across a b ib y y).mp h)))

#print axioms gapEnumeration
#print axioms bandEnumeration
end RegularJordan.BoundaryCensus
