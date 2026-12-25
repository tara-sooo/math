import CurvedJ3.StarOrient

/-! A single chosen turn-orbit contains exactly one flag of each actual
arm, and exactly one flag of each actual incident sector. -/
noncomputable section
namespace CurvedJ3.StarOrder
open Equiv StarOrient
variable {I D J : Type*} (a b : Perm I)

abbrev Reach (x y : I) := Relation.EqvGen (fun i j => j=a i ∨ j=b i) x y
abbrev Orbit (x : I) := {i : I // (a*b).SameCycle x i}

/-- An actual fiber of cardinality exactly two; no fiber enumeration or
order is assumed. -/
structure Fiber (p : I → D) (s : Perm I) : Prop where
  onto : Function.Surjective p
  stay : ∀ i, p (s i)=p i
  partners : ∀ {i j}, p i=p j → j=i ∨ j=s i

private theorem b_iff (ib : Function.Involutive b) (x y : I) :
    (a*b).SameCycle x (b y) ↔ (a*b).SameCycle x (a y) := by
  rw [←Perm.sameCycle_apply_right (f:=a*b) (x:=x) (y:=b y)]
  change (a*b).SameCycle x (a (b (b y))) ↔ (a*b).SameCycle x (a y)
  rw [ib y]

private theorem no_opposite (ia : Function.Involutive a) (ib : Function.Involutive b)
    (fa : ∀ i, a i≠i) (fb : ∀ i, b i≠i) {x y} (inFirst : (a*b).SameCycle x y) :
    ¬(a*b).SameCycle x (a y) := fun v => opposite a b ia ib fa fb y (inFirst.symm.trans v)

private theorem biject (s : Perm I) (x : I) (p : I → D) (fiber : Fiber p s)
    (exactly : ∀ y, (((a*b).SameCycle x y ∨ (a*b).SameCycle x (s y)) ∧
      ((a*b).SameCycle x y → ¬(a*b).SameCycle x (s y)))) :
    Function.Bijective (fun y : Orbit a b x => p y.1) := by
  constructor
  · intro y z he
    rcases fiber.partners he with e|e
    · exact Subtype.ext e.symm
    · exact ((exactly y).2 y.2 (e ▸ z.2)).elim
  · intro d
    obtain ⟨y,hy⟩ := fiber.onto d
    rcases (exactly y).1 with u|u
    · exact ⟨⟨y,u⟩,hy⟩
    · exact ⟨⟨s y,u⟩,(fiber.stay y).trans hy⟩

/-- For a connected physical link/base boundary component, the restriction
of the genuine quotient `p` to one chosen oriented orbit is a bijection.
The definition's forward action is definitionally `y ↦ p y.val`. -/
noncomputable def cover_equiv (ia : Function.Involutive a) (ib : Function.Involutive b)
    (fa : ∀ i, a i≠i) (fb : ∀ i, b i≠i) (conn : ∀ i j, Reach a b i j)
    (x : I) (p : I → D) (fiber : Fiber p a) : Orbit a b x ≃ D :=
  Equiv.ofBijective _ (biject a b a x p fiber fun y =>
    ⟨orientable a b ia ib conn x y,no_opposite a b ia ib fa fb⟩)

/-- The same orbit also bijects to the fibers of the other physical switch,
so the successor construction gives every genuine sector exactly once. -/
noncomputable def sector_equiv (ia : Function.Involutive a) (ib : Function.Involutive b)
    (fa : ∀ i, a i≠i) (fb : ∀ i, b i≠i) (conn : ∀ i j, Reach a b i j)
    (x : I) (p : I → J) (fiber : Fiber p b) : Orbit a b x ≃ J :=
  Equiv.ofBijective _ (biject a b b x p fiber fun y =>
    ⟨(orientable a b ia ib conn x y).imp_right (b_iff a b ib x y).mpr,
     fun hx hy => no_opposite a b ia ib fa fb hx ((b_iff a b ib x y).mp hy)⟩)

structure Order (D J : Type*) (inc : D → J → Prop) where
  rot : Perm D
  between : D ≃ J
  transitive : ∀ u v, ∃ n : ℕ, (rot^[n]) u=v
  before : ∀ d, inc d (between d)
  after : ∀ d, inc (rot d) (between d)

/-- Order the actual arms cyclically and place each *actual* sector exactly
once between its two consecutive arms. No ambient/global orientation is
needed: the starting flag only chooses a local orientation. -/
theorem local_order [Finite I] (ia : Function.Involutive a) (ib : Function.Involutive b)
    (fa : ∀ i, a i≠i) (fb : ∀ i, b i≠i) (conn : ∀ i j, Reach a b i j) (x : I)
    (arm : I → D) (face : I → J) (dF : Fiber arm a) (jF : Fiber face b)
    (inc : D → J → Prop) (touch : ∀ i, inc (arm i) (face i)) : Nonempty (Order D J inc) := by
  let T := a*b
  let towards : Perm (Orbit a b x) := T.subtypePerm (fun _ => Perm.sameCycle_apply_right)
  let L := cover_equiv a b ia ib fa fb conn x arm dF
  let R := sector_equiv a b ia ib fa fb conn x face jF
  let turn : Perm D := L.symm.trans (towards.trans L)
  have lift : Function.Semiconj (fun z : Orbit a b x => z.1) towards T := fun _ => rfl
  have toD : Function.Semiconj L towards turn := by
    intro z; simp [turn]
  refine ⟨⟨turn,L.symm.trans R,?_,?_,?_⟩⟩
  · intro d d'
    let u := L.symm d; let v := L.symm d'
    have path := u.2.symm.trans v.2
    obtain ⟨n,hn⟩ := path.exists_nat_pow_eq
    have step : (towards^[n]) u=v := by
      apply Subtype.ext
      exact (lift.iterate_right n u).trans (by simpa only [←Perm.coe_pow] using hn)
    refine ⟨n,?_⟩
    have res := (toD.iterate_right n u).symm.trans (congrArg L step)
    simpa only [u,v,L.apply_symm_apply] using res
  · intro d
    let z := L.symm d
    have hd : arm z.1=d := L.apply_symm_apply d
    change inc d (face z.1)
    exact hd ▸ touch z.1
  · intro d
    let z := L.symm d
    change inc (arm (a (b z.1))) (face z.1)
    rw [dF.stay,←jF.stay z.1]; exact touch (b z.1)

end CurvedJ3.StarOrder
