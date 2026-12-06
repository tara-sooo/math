import CurvedDudeney.EnumerationFree.Exterior
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.EnumerationFree
open scoped BigOperators Matrix Classical

abbrev Word := FreeGroup (Fin 2)
abbrev LinearGroup := (Matrix (Fin 2) (Fin 2) ℝ)ˣ

/-- The two generators of the theta graph after collapsing the reference
owner edge. Source-based composition uses rightmost map first. -/
def ownerWord (i : Fin 3) : Word :=
  if i.val=0 then 1 else if i.val=1 then FreeGroup.of (0 : Fin 2)
  else FreeGroup.of (1 : Fin 2)

def pathWord {D : Three} {G : RetainedDiagram D} {O : Overlap G}
    (P : EdgePath O) : ℕ → Word
  | 0 => 1
  | n+1 =>
    if n%2=0 then
      (if (P.edge n).1=.source then ownerWord (G.owner (P.edge n).2)
        else (ownerWord (G.owner (P.edge n).2))⁻¹) * pathWord P n
    else pathWord P n

def returnWord {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} (E : ExteriorData S)
    (i : Fin (2*E.m)) : Word :=
  pathWord (syncPath S (E.leaf i)) (syncPath S (E.leaf i)).length

/-- Integral Heisenberg group, with multiplication as in section 7.5. -/
@[ext] structure Heisenberg where
  x : ℤ
  y : ℤ
  z : ℤ

def heisMul (a b : Heisenberg) : Heisenberg :=
  ⟨a.x+b.x,a.y+b.y,a.z+b.z+a.x*b.y⟩
def heisInv (a : Heisenberg) : Heisenberg :=
  ⟨-a.x,-a.y,-a.z+a.x*a.y⟩

instance : Group Heisenberg where
  one := ⟨0,0,0⟩
  mul := heisMul
  inv := heisInv
  mul_assoc a b c := by
    apply Heisenberg.ext
    · change (a.x+b.x)+c.x=a.x+(b.x+c.x)
      ring
    · change (a.y+b.y)+c.y=a.y+(b.y+c.y)
      ring
    · change (a.z+b.z+a.x*b.y)+c.z+(a.x+b.x)*c.y =
        a.z+(b.z+c.z+b.x*c.y)+a.x*(b.y+c.y)
      ring
  one_mul a := by
    apply Heisenberg.ext
    · change 0+a.x=a.x
      ring
    · change 0+a.y=a.y
      ring
    · change 0+a.z+0*a.y=a.z
      ring
  mul_one a := by
    apply Heisenberg.ext
    · change a.x+0=a.x
      ring
    · change a.y+0=a.y
      ring
    · change a.z+0+a.x*0=a.z
      ring
  inv_mul_cancel a := by
    apply Heisenberg.ext
    · change -a.x+a.x=0
      ring
    · change -a.y+a.y=0
      ring
    · change (-a.z+a.x*a.y)+a.z+(-a.x)*a.y=0
      ring

theorem heis_commutator (a b : Heisenberg) :
    a*b*a⁻¹*b⁻¹ = ⟨0,0,a.x*b.y-b.x*a.y⟩ := by
  apply Heisenberg.ext
  · change ((a.x+b.x)+(-a.x))+(-b.x)=0
    ring
  · change ((a.y+b.y)+(-a.y))+(-b.y)=0
    ring
  · change (a.z+b.z+a.x*b.y+(-a.z+a.x*a.y)+(a.x+b.x)*(-a.y))+
      (-b.z+b.x*b.y)+(a.x+b.x+(-a.x))*(-b.y)=a.x*b.y-b.x*a.y
    ring

def heis : Word →* Heisenberg :=
  FreeGroup.lift (fun i : Fin 2 => if i=0 then ⟨1,0,0⟩ else ⟨0,1,0⟩)

/-- Coordinates of the free abelianization, via the canonical
Heisenberg representation. -/
def wordAb (w : Word) : ℤ × ℤ := ((heis w).x,(heis w).y)

theorem wordAb_mul (u v : Word) : wordAb (u*v)=wordAb u+wordAb v := by
  unfold wordAb
  rw [map_mul]
  rfl

theorem wordAb_inv (w : Word) : wordAb w⁻¹ = -wordAb w := by
  unfold wordAb
  rw [map_inv]
  rfl

theorem wordAb_one : wordAb (1 : Word) = 0 := by
  unfold wordAb
  rw [map_one]
  rfl

theorem wordAb_square_zero (w : Word) (h : wordAb (w*w)=0) :
    wordAb w=0 := by
  rw [wordAb_mul] at h
  apply Prod.ext
  · have hx := congrArg Prod.fst h
    change (wordAb w).1+(wordAb w).1=0 at hx
    change (wordAb w).1=0
    omega
  · have hy := congrArg Prod.snd h
    change (wordAb w).2+(wordAb w).2=0 at hy
    change (wordAb w).2=0
    omega

theorem word_heis_commutator (u v : Word) :
    heis (u*v*u⁻¹*v⁻¹) =
      ⟨0,0,(wordAb u).1*(wordAb v).2-(wordAb v).1*(wordAb u).2⟩ := by
  simp only [map_mul,map_inv]
  exact heis_commutator _ _

/-- The off-line bridge argument uses only the integral determinant. -/
theorem independent_bridge (c t : ℤ × ℤ) (a b : ℤ)
    (hc : a*c.1+b*c.2=0) (ht : a*t.1+b*t.2≠0)
    (hd : c.1*t.2-t.1*c.2=0) : c=0 := by
  have hx : c.1*(a*t.1+b*t.2)=0 := by
    calc
      _ = t.1*(a*c.1+b*c.2)+b*(c.1*t.2-t.1*c.2) := by ring
      _ = 0 := by rw [hc,hd]; ring
  have hy : c.2*(a*t.1+b*t.2)=0 := by
    calc
      _ = t.2*(a*c.1+b*c.2)-a*(c.1*t.2-t.1*c.2) := by ring
      _ = 0 := by rw [hc,hd]; ring
  exact Prod.ext ((mul_eq_zero.mp hx).resolve_right ht) ((mul_eq_zero.mp hy).resolve_right ht)

structure EndpointClasses {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    (C : CornerComponents E) where
  c : ℕ
  classOf : Fin (2*E.m) → Fin c
  onto : Function.Surjective classOf
  exactClass : ∀ i j, classOf i=classOf j ↔
    Relation.ReflTransGen E.endpointRelation i j
  classCorner : Fin c → Fin C.count
  cornerExact : ∀ i, classCorner (classOf i)=C.component (E.siteOf i)
  treeBoundary : ∀ q, C.rank q=0 → ∃! a, classCorner a=q

/-- Real flags. The boundary circuit alternates crossing a corner band
and switching to the adjacent flag in the actual physical vertex disk. -/
abbrev RibbonFlag {D : Three} (G : RetainedDiagram D) := Occurrence G × Bool

structure RibbonIncidence {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} (E : ExteriorData S) where
  switch : Equiv.Perm (RibbonFlag S.diagram)
  switchInvolution : Function.Involutive switch
  internalSwitch : ∀ f, S.overlap.twin f.1≠f.1 →
    switch f=(S.overlap.twin f.1,if S.overlap.flip f.1 then !f.2 else f.2)
  exteriorSwitch : ∀ i, switch ((E.leaf i).val,globalStartBit S (E.leaf i).val)=
    ((E.leaf (E.next.symm i)).val,!globalStartBit S (E.leaf (E.next.symm i)).val)
  circuit : Equiv.Perm (RibbonFlag S.diagram)
  circuitExact : ∀ f, circuit f=switch (congruent f.1,f.2)
  circuitCount : ℕ
  circuitOf : RibbonFlag S.diagram → Fin circuitCount
  circuitOnto : Function.Surjective circuitOf
  circuitClass : ∀ f g, circuitOf f=circuitOf g ↔
    Relation.ReflTransGen (fun a b => circuit a=b) f g

/-- Boundary circuit partition for N, corner blocks and closed occurrence
blocks. The supply must be constructed from ribbon flags and actual
whole-twin paths. A complement is a chain, not an arbitrary surface. -/
inductive ComplementKind
  | disk | annulus | mobius
  deriving DecidableEq

structure ComplementBlocks {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} (Q : EndpointClasses C) where
  count : ℕ
  kind : Fin count → ComplementKind
  boundaryBlock : Fin Q.c → Fin count
  diskCount : ℕ
  annuli : ℕ
  mobius : ℕ
  disksExact : diskCount=(Finset.univ.filter (fun b => kind b=.disk)).card
  annuliExact : annuli=(Finset.univ.filter (fun b => kind b=.annulus)).card
  mobiusExact : mobius=(Finset.univ.filter (fun b => kind b=.mobius)).card
  boundaryCount : ∀ b, (Finset.univ.filter (fun q => boundaryBlock q=b)).card =
    (if kind b=.annulus then 2 else 1)
  disksFromTrees : diskCount+4=E.m
  totalBoundary : Q.c=diskCount+2*annuli+mobius
  diskTree : ∀ q, kind (boundaryBlock q)=.disk ↔ C.rank (Q.classCorner q)=0

theorem strip_relation {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} {Q : EndpointClasses C} (B : ComplementBlocks Q) :
    Q.c+4=E.m+2*B.annuli+B.mobius := by
  have hd := B.disksFromTrees
  have hb := B.totalBoundary
  omega

/-- Actual based boundary words and the generators contributed by N
and its complement. All three word relations are explicit targets. -/
structure StripWords {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} (Q : EndpointClasses C) where
  ribbon : RibbonIncidence E
  blocks : ComplementBlocks Q
  Nloop : Fin (E.m-1) → Word
  bridge : Fin blocks.annuli → Word
  core : Fin blocks.mobius → Word
  boundaryWord : Fin Q.c → Word
  circuit : Fin Q.c → List (Fin (2*E.m) × Bool)
  circuitNonempty : ∀ q, circuit q≠[]
  circuitExact : ∀ q i, Q.classOf i=q ↔
    ∃ j b, (j,b)∈circuit q ∧ i=(if b then E.next j else j)
  circuitStep : ∀ q u v, (u,v)∈(circuit q).zip ((circuit q).tail++(circuit q).take 1) →
    E.partnerVertex u.1 u.2=(if v.2 then E.next v.1 else v.1)
  baseWord : Fin Q.c → Word
  wordExact : ∀ q, boundaryWord q=baseWord q *
    (((circuit q).reverse.map (fun f => returnWord E f.1)).prod) * (baseWord q)⁻¹
  boundaryInN : ∀ q, boundaryWord q∈Subgroup.closure (Set.range Nloop)
  generation : Subgroup.closure (Set.range Nloop ∪ Set.range bridge ∪ Set.range core)=⊤
  diskWord : ∀ q, blocks.kind (blocks.boundaryBlock q)=.disk → boundaryWord q=1
  annulusId : Fin blocks.annuli ↪ Fin blocks.count
  annulusExact : ∀ b, blocks.kind b=.annulus ↔ b∈Set.range annulusId
  mobiusId : Fin blocks.mobius ↪ Fin blocks.count
  mobiusExact : ∀ b, blocks.kind b=.mobius ↔ b∈Set.range mobiusId
  annulusWord : ∀ q r a, q≠r → blocks.boundaryBlock q=annulusId a →
    blocks.boundaryBlock r=annulusId a →
    ∃ eps : ℤ, (eps=1 ∨ eps=-1) ∧
      boundaryWord r=bridge a*(boundaryWord q)^eps*(bridge a)⁻¹
  mobiusWord : ∀ q b, blocks.boundaryBlock q=mobiusId b →
    ∃ w : Word, boundaryWord q=w*(core b*core b)*w⁻¹ ∨
      boundaryWord q=w*(core b*core b)⁻¹*w⁻¹
  evenAbelian : ∃ a : Fin (E.m-1) → ℤ,
    (∑ q : Fin Q.c, wordAb (boundaryWord q)) =
      2 • (∑ j : Fin (E.m-1), a j • wordAb (Nloop j))

/-- Actual linear image and finite-angle relation. The gauge uses owner
zero as reference; alignment is the inverse of an actual cross path. -/
structure HolonomyData {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} {Q : EndpointClasses C} (B : StripWords Q) where
  linear : Word →* LinearGroup
  ownerLinear : ∀ i, (linear (ownerWord i)).val =
    Gamma.motionCoef ((D.motion i).trans (D.motion 0).symm)
  alignIndex : Fin (2*E.m)
  alignCross : E.onSource alignIndex ∧ ¬ E.onSource (E.mate alignIndex)
  alignment : Plane ≃ᵢ Plane
  alignmentExact : alignment=
    (pathMotion (syncPath S (E.leaf alignIndex)) (syncPath S (E.leaf alignIndex)).length).symm
  alignedOwner : Fin 3 → Word
  alignedOwnerExact : ∀ i, (linear (alignedOwner i)).val =
    Gamma.motionCoef ((D.motion i).trans alignment)
  orthogonal : ∀ w, (linear w).val.transpose*(linear w).val=1
  determinant : Word →* (ℝˣ)
  detExact : ∀ w, (determinant w).val=(linear w).val.det
  determinantSign : ∀ w, (determinant w).val=1 ∨ (determinant w).val=-1
  returnLinear : Fin (2*E.m) → LinearGroup
  returnExact : ∀ i, (returnLinear i).val =
    Gamma.motionCoef (let f := pathMotion (syncPath S (E.leaf i)) (syncPath S (E.leaf i)).length
      if E.onSource i then
        if E.onSource (E.mate i) then f else f.trans alignment
      else
        if E.onSource (E.mate i) then alignment.symm.trans f
        else (alignment.symm.trans f).trans alignment)
  endpointRotation : ∀ q, (linear (B.boundaryWord q)).val.det=1
  angleBracket : ∀ q, ∃ sign : ℤ, (sign=1 ∨ sign=-1) ∧
    let angle := (sign : ℝ)*(∑ i : Fin (2*E.m),
      if Q.classOf i=q then
        if E.onSource i then outerSectorAngle .source (E.vertex i)
        else -outerSectorAngle .target (E.vertex i)
      else 0)
    (linear (B.boundaryWord q)).val 0 0=Real.cos angle ∧
    (linear (B.boundaryWord q)).val 1 0=Real.sin angle
  nonidentityAnnulus : ∀ q, linear (B.boundaryWord q)≠1 →
    ∃ r, r≠q ∧ B.blocks.boundaryBlock r=B.blocks.boundaryBlock q ∧
      B.blocks.kind (B.blocks.boundaryBlock q)=.annulus ∧
      Q.classCorner r=Q.classCorner q ∧ C.rank (Q.classCorner q)=1 ∧
      linear (B.boundaryWord r)≠1 ∧
      ∀ n : ℕ, (linear (B.boundaryWord q))^n=1 ↔ (linear (B.boundaryWord r))^n=1

def CertifiedStripWords : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I) (W : WholeArcPartition F)
    (S : SynchronizedIncidence W) (E : ExteriorData S), ExteriorBudget E →
    ∀ C : CornerComponents E, CornerBalances C →
      ∃ (Q : EndpointClasses C) (B : StripWords Q), Nonempty (HolonomyData B)

end CurvedDudeney.EnumerationFree
