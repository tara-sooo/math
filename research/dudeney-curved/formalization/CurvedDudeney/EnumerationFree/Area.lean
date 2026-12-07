import CurvedDudeney.EnumerationFree.StripWords

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.EnumerationFree
open scoped BigOperators Matrix Classical

abbrev Coord := ℝ × ℝ
abbrev CoordEdge := Coord × Coord

def detSum (es : List CoordEdge) : ℝ :=
  (es.map fun e => coordDet e.1 e.2).sum

theorem detSum_perm {es fs : List CoordEdge} (h : es.Perm fs) :
    detSum es=detSum fs := (h.map (fun e : CoordEdge => coordDet e.1 e.2)).sum_eq

@[simp] theorem detSum_append (es fs : List CoordEdge) :
    detSum (es++fs)=detSum es+detSum fs := by simp [detSum]

theorem detSum_reverse (es : List CoordEdge) :
    detSum (es.map fun e => (e.2,e.1)) = -detSum es := by
  induction es with
  | nil => simp [detSum]
  | cons e es ih =>
    simp only [detSum,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,coordDet_reverse]
    ring

structure AffineCoordinates where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  tx : ℝ
  ty : ℝ

def AffineCoordinates.lin (A : AffineCoordinates) (p : Coord) : Coord :=
  (A.a*p.1+A.b*p.2,A.c*p.1+A.d*p.2)
def AffineCoordinates.apply (A : AffineCoordinates) (p : Coord) : Coord :=
  ((A.lin p).1+A.tx,(A.lin p).2+A.ty)
def AffineCoordinates.det (A : AffineCoordinates) : ℝ := A.a*A.d-A.b*A.c
def AffineCoordinates.potential (A : AffineCoordinates) (p : Coord) : ℝ :=
  coordDet (A.tx,A.ty) (A.lin p)

theorem det_affine (A : AffineCoordinates) (p q : Coord) :
    coordDet (A.apply p) (A.apply q) =
      A.det*coordDet p q+A.potential q-A.potential p := by
  simp only [AffineCoordinates.apply,AffineCoordinates.lin,
    AffineCoordinates.det,AffineCoordinates.potential,coordDet]
  ring

def closedEdges (es : List CoordEdge) : Prop :=
  (es.map Prod.fst).Perm (es.map Prod.snd)

theorem detSum_affine (A : AffineCoordinates) (es : List CoordEdge) :
    detSum (es.map fun e => (A.apply e.1,A.apply e.2)) =
      A.det*detSum es+(es.map fun e => A.potential e.2).sum-
        (es.map fun e => A.potential e.1).sum := by
  induction es with
  | nil => simp [detSum]
  | cons e es ih =>
    simp only [detSum,List.map_cons,List.sum_cons] at ih ⊢
    rw [det_affine,ih]
    ring

theorem detSum_closed_affine (A : AffineCoordinates) (es : List CoordEdge)
    (h : closedEdges es) :
    detSum (es.map fun e => (A.apply e.1,A.apply e.2))=A.det*detSum es := by
  have hp := (h.map A.potential).sum_eq
  simp only [List.map_map,Function.comp_def] at hp
  rw [detSum_affine,← hp]
  ring

def positiveTransport (A : AffineCoordinates) (es : List CoordEdge) : List CoordEdge := by
  classical
  let fs := es.map fun e => (A.apply e.1,A.apply e.2)
  exact if A.det=1 then fs else fs.map fun e => (e.2,e.1)

theorem detSum_positiveTransport (A : AffineCoordinates) (es : List CoordEdge)
    (hc : closedEdges es) (hd : A.det=1 ∨ A.det=-1) :
    detSum (positiveTransport A es)=detSum es := by
  classical
  rcases hd with hd|hd
  · simp [positiveTransport,hd,detSum_closed_affine A es hc]
  · have hn : A.det≠1 := by rw [hd]; norm_num
    rw [positiveTransport,if_neg hn,detSum_reverse,detSum_closed_affine A es hc,hd]
    ring

/-- A full side is a chain whose endpoints may coincide after separation.
Collinearity refers to a given direction, even if the total side is zero. -/
def onCoordLine (p v q : Coord) : Prop :=
  ∃ t : ℝ, q=(p.1+t*v.1,p.2+t*v.2)

theorem det_on_line (p v x y : Coord) (hx : onCoordLine p v x)
    (hy : onCoordLine p v y) :
    coordDet x y=coordDet p y-coordDet p x := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  unfold coordDet
  ring

theorem chain_potential {p q : Coord} {es : List CoordEdge}
    (C : EndpointChain p q es) (f : Coord → ℝ)
    (h : ∀ e ∈ es, coordDet e.1 e.2=f e.2-f e.1) :
    detSum es=f q-f p := by
  induction C with
  | nil p => simp [detSum]
  | cons p q r es C ih =>
    have he := h (p,q) (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    simp only [detSum,List.map_cons,List.sum_cons] at ht ⊢
    rw [he,ht]
    ring

theorem chain_collinear_det {p q : Coord} {es : List CoordEdge}
    (C : EndpointChain p q es) (v : Coord)
    (hl : ∀ e ∈ es, onCoordLine p v e.1 ∧ onCoordLine p v e.2) :
    detSum es=coordDet p q := by
  have h := chain_potential C (coordDet p)
    (fun e he => det_on_line p v e.1 e.2 (hl e he).1 (hl e he).2)
  have hz : coordDet p p=0 := by unfold coordDet; ring
  simpa only [hz,sub_zero] using h

def triangleVertex (i : Fin 3) : Coord :=
  if i.val=0 then (0,0) else if i.val=1 then (2,0) else (1,Real.sqrt 3)

def joinThree (es : Fin 3 → List CoordEdge) : List CoordEdge :=
  es 0++es 1++es 2
def joinFour (es : Fin 4 → List CoordEdge) : List CoordEdge :=
  es 0++es 1++es 2++es 3

/-- Decoded separated coordinates, not a dissection: side lengths may be
negative or zero, vertex positions need not be injective. -/
structure CollapsedSides where
  T : Fin 3 → List CoordEdge
  S : Fin 4 → List CoordEdge
  Tdir : Fin 3 → Coord
  Sdir : Fin 4 → Coord
  Tchain : ∀ i, EndpointChain (triangleVertex i) (triangleVertex (i+1)) (T i)
  Schain : ∀ i, EndpointChain (0,0) (0,0) (S i)
  Tline : ∀ i e, e∈T i → onCoordLine (triangleVertex i) (Tdir i) e.1 ∧
    onCoordLine (triangleVertex i) (Tdir i) e.2
  Sline : ∀ i e, e∈S i → onCoordLine (0,0) (Sdir i) e.1 ∧
    onCoordLine (0,0) (Sdir i) e.2

theorem collapsedSides_area (B : CollapsedSides) :
    detSum (joinThree B.T)=2*Real.sqrt 3 ∧ detSum (joinFour B.S)=0 := by
  have hT (i : Fin 3) := chain_collinear_det (B.Tchain i) (B.Tdir i) (B.Tline i)
  have hS (i : Fin 4) := chain_collinear_det (B.Schain i) (B.Sdir i) (B.Sline i)
  constructor
  · simp only [joinThree,detSum_append,hT]
    norm_num [triangleVertex,coordDet,Fin.add_def]
  · simp [joinFour,hS,coordDet]

/-- First obstruction: decoded actual per-owner cycles and whole internal
twins, with same-side collinear chains. The lists are the coordinates of
the finite synchronized incidence, not lists of candidate dissections. -/
structure FirstAreaWitness where
  sides : CollapsedSides
  sourceCycles : Fin 3 → List CoordEdge
  targetCycles : Fin 3 → List CoordEdge
  motion : Fin 3 → AffineCoordinates
  closed : ∀ i, closedEdges (sourceCycles i)
  detSign : ∀ i, (motion i).det=1 ∨ (motion i).det=-1
  transport : ∀ i, (targetCycles i).Perm (positiveTransport (motion i) (sourceCycles i))
  sourceInternal : List CoordEdge
  targetInternal : List CoordEdge
  sourcePartition : (joinThree sourceCycles).Perm
    (joinThree sides.T ++ sourceInternal ++ sourceInternal.map (fun e => (e.2,e.1)))
  targetPartition : (joinThree targetCycles).Perm
    (joinFour sides.S ++ targetInternal ++ targetInternal.map (fun e => (e.2,e.1)))

theorem first_area_impossible (A : FirstAreaWitness) : False := by
  have hs := detSum_perm A.sourcePartition
  have ht := detSum_perm A.targetPartition
  simp only [detSum_append,detSum_reverse] at hs ht
  have hc (i : Fin 3) : detSum (A.targetCycles i)=detSum (A.sourceCycles i) :=
    (detSum_perm (A.transport i)).trans
      (detSum_positiveTransport _ _ (A.closed i) (A.detSign i))
  have he : detSum (joinThree A.targetCycles)=detSum (joinThree A.sourceCycles) := by
    simp only [joinThree,detSum_append,hc]
  obtain ⟨hT,hS⟩ := collapsedSides_area A.sides
  have hp : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  linarith only [hs,ht,he,hT,hS,hp]

/-- A finite linear encoding with an actual real solution. Decoding must
recover the stated equations/partitions from the separated solution.
No functional on all of R occurs. -/
structure FirstAreaEncoding (K : Subfield ℝ) where
  rows : ℕ
  columnCount : ℕ
  M : Matrix (Fin rows) (Fin columnCount) K
  b0 : Fin rows → K
  b1 : Fin rows → K
  actual : Fin columnCount → ℝ
  actualSolves : realMatrix M *ᵥ actual =
    fun i => (b0 i : ℝ)+equalAreaSide*(b1 i : ℝ)
  decode : ∀ x : Fin columnCount → K, M *ᵥ x=b0 → FirstAreaWitness

theorem first_area_from_system (K : Subfield ℝ) (ha : equalAreaSide ∉ K)
    (A : FirstAreaEncoding K) : False := by
  obtain ⟨⟨x,hx⟩,_⟩ := separate_finite_system K equalAreaSide ha
    A.M A.b0 A.b1 A.actual A.actualSolves
  exact first_area_impossible (A.decode x hx)

/-- Second obstruction: after constructing potentials, both face
boundary lists partition into opposite determinant contributions.
S is in its GLOBAL negative orientation. Translation of a closed list
does not change its determinant sum (detSum_closed_affine). -/
structure SecondAreaWitness where
  sides : CollapsedSides
  first : List CoordEdge
  second : List CoordEdge
  partition : (joinThree sides.T ++
    (joinFour sides.S).map (fun e => (e.2,e.1))).Perm (first++second)
  cancellation : detSum second= -detSum first

theorem second_area_impossible (A : SecondAreaWitness) : False := by
  have he := detSum_perm A.partition
  simp only [detSum_append,detSum_reverse,A.cancellation] at he
  obtain ⟨ht,hs⟩ := collapsedSides_area A.sides
  have hp : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  linarith only [he,ht,hs,hp]

abbrev Vec2 := Fin 2 → ℝ
abbrev Potentials (c : ℕ) := Fin c → Vec2
abbrev PairVectors (m : ℕ) := Fin m → Vec2
abbrev FaceSums := Fin 2 → Vec2

/-- The actual frame matrices are unknown until identity holonomy is
proved. Their consistency is a separate geometric/group obligation. -/
structure VectorFrames {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} (Q : EndpointClasses C) where
  frame : Fin (2*E.m) → LinearGroup
  pairLinear : Fin E.m → LinearGroup
  frameStart : ∀ e,
    frame (E.next (E.pairCount.symm (e,true))) =
      pairLinear e*frame (E.pairCount.symm (e,false))
  frameEnd : ∀ e,
    frame (E.pairCount.symm (e,true)) =
      pairLinear e*frame (E.next (E.pairCount.symm (e,false)))
  preservedStart : ∀ e, Q.classOf (E.next (E.pairCount.symm (e,true))) =
    Q.classOf (E.pairCount.symm (e,false))
  preservedEnd : ∀ e, Q.classOf (E.pairCount.symm (e,true)) =
    Q.classOf (E.next (E.pairCount.symm (e,false)))

def d0 {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} {Q : EndpointClasses C} (B : VectorFrames Q) :
    Potentials Q.c →ₗ[ℝ] PairVectors E.m :=
  LinearMap.pi fun e =>
    let i := E.pairCount.symm (e,false)
    ((B.frame (E.next i)).val.mulVecLin).comp (LinearMap.proj (Q.classOf (E.next i))) -
    ((B.frame i).val.mulVecLin).comp (LinearMap.proj (Q.classOf i))

def faceIndex (c : Placement) : Fin 2 := if c=.source then 0 else 1

def d1 {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} {Q : EndpointClasses C} (B : VectorFrames Q) :
    PairVectors E.m →ₗ[ℝ] FaceSums :=
  LinearMap.pi fun (c : Fin 2) => ∑ e : Fin E.m,
    ((if faceIndex ((E.leaf (E.pairCount.symm (e,false))).val.1)=c
      then (LinearMap.proj e : PairVectors E.m →ₗ[ℝ] Vec2) else 0) -
    (if faceIndex ((E.leaf (E.pairCount.symm (e,true))).val.1)=c
      then (B.pairLinear e).val.mulVecLin.comp (LinearMap.proj e : PairVectors E.m →ₗ[ℝ] Vec2) else 0))

theorem vector_dimension (n : ℕ) : Module.finrank ℝ (Fin n → Vec2)=2*n := by
  simp [Module.finrank_pi_fintype,Vec2,Nat.mul_comm]

theorem vector_exactness {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} {Q : EndpointClasses C} (B : VectorFrames Q)
    (hc : Q.c+2=E.m) (hi : Function.Injective (d0 B))
    (hs : Function.Surjective (d1 B)) (hz : (d1 B).comp (d0 B)=0) :
    LinearMap.range (d0 B)=LinearMap.ker (d1 B) := by
  apply finite_vector_completeness (d0 B) (d1 B) hi hs hz
  change Module.finrank ℝ (Fin Q.c → Vec2)+Module.finrank ℝ (Fin 2 → Vec2)=
    Module.finrank ℝ (Fin E.m → Vec2)
  rw [vector_dimension,vector_dimension,vector_dimension]
  omega

/-- Integer side-pair incidence, with a loop counted twice. -/
def sidePairMatrix {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} (E : ExteriorData S)
    (K : Subfield ℝ) : Matrix (Fin 7) (Fin E.m) K :=
  fun r e =>
    (if E.side (E.pairCount.symm (e,false))=r then 1 else 0) +
    (if E.side (E.pairCount.symm (e,true))=r then 1 else 0)

def Ttotals (K : Subfield ℝ) : Fin 7 → K :=
  fun r => if r.val<3 then 2 else 0
def Stotals (K : Subfield ℝ) : Fin 7 → K :=
  fun r => if r.val<3 then 0 else 1

def pairLengths {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} (E : ExteriorData S) :
    Fin E.m → ℝ := fun e => E.length (E.pairCount.symm (e,false))

/-- Concrete finite vector supply. The two actual maps are d0 and d1,
not arbitrary linear maps with a desired range. Signed side lengths
decode to compatible closed vectors, then potentials and paired
determinant contributions. -/
structure SecondAreaEncoding {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} (Q : EndpointClasses C) where
  frames : VectorFrames Q
  d0Injective : Function.Injective (d0 frames)
  d1Surjective : Function.Surjective (d1 frames)
  zeroComposite : (d1 frames).comp (d0 frames)=0
  actualSolves : realMatrix (sidePairMatrix E (⊥ : Subfield ℝ)) *ᵥ pairLengths E =
    fun r => (Ttotals (⊥ : Subfield ℝ) r : ℝ)+equalAreaSide*(Stotals (⊥ : Subfield ℝ) r : ℝ)
  vectors : (Fin E.m → (⊥ : Subfield ℝ)) → PairVectors E.m
  vectorsClosed : ∀ x, sidePairMatrix E (⊥ : Subfield ℝ) *ᵥ x=Ttotals (⊥ : Subfield ℝ) →
    d1 frames (vectors x)=0
  decode : ∀ x, sidePairMatrix E (⊥ : Subfield ℝ) *ᵥ x=Ttotals (⊥ : Subfield ℝ) →
    ∀ w : Potentials Q.c, d0 frames w=vectors x → SecondAreaWitness

theorem second_area_from_system {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} {S : SynchronizedIncidence W} {E : ExteriorData S}
    {C : CornerComponents E} {Q : EndpointClasses C}
    (hc : Q.c+2=E.m) (A : SecondAreaEncoding Q) : False := by
  have ha : equalAreaSide ∉ (⊥ : Subfield ℝ) := fun h =>
    scale_not_realCyclotomic ((bot_le : (⊥ : Subfield ℝ)≤Zeta.realCyclotomic) h)
  obtain ⟨⟨x,hx⟩,_⟩ := separate_finite_system (⊥ : Subfield ℝ) equalAreaSide ha
    (sidePairMatrix E (⊥ : Subfield ℝ)) (Ttotals (⊥ : Subfield ℝ))
      (Stotals (⊥ : Subfield ℝ)) (pairLengths E) A.actualSolves
  have he := vector_exactness A.frames hc A.d0Injective A.d1Surjective A.zeroComposite
  have hk : A.vectors x ∈ LinearMap.ker (d1 A.frames) := A.vectorsClosed x hx
  rw [← he] at hk
  obtain ⟨w,hw⟩ := hk
  exact second_area_impossible (A.decode x hx w hw)

end CurvedDudeney.EnumerationFree
