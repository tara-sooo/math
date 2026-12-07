import CurvedDudeney.Epsilon.EnumerationFree.SidePaths

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Epsilon
open EnumerationFree
open scoped BigOperators Matrix Classical

theorem successorChain_balance {X Y : Type} {next : X → X}
    {p q : X} {is : List X} (C : SuccessorChain next p q is) (point : X → Y) :
    (point q :: is.map point).Perm
      (point p :: is.map (fun i => point (next i))) := by
  induction C with
  | nil p => simp
  | cons p q is C ih =>
    simp only [List.map_cons]
    exact (List.Perm.swap _ _ _).trans (ih.cons _)

theorem successorChain_closed {X Y : Type} {next : X → X}
    {p : X} {is : List X} (C : SuccessorChain next p p is) (point : X → Y) :
    (is.map point).Perm (is.map (fun i => point (next i))) :=
  (successorChain_balance C point).cons_inv

section Tags
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} (S : SynchronizedIncidence W)

abbrev TagEdge (G : RetainedDiagram D) := PhysicalSite G × PhysicalSite G

def orientedForward (c : Placement) (flipAll : Bool) (e : Fin S.diagram.edgeCount) : Bool :=
  if flipAll then !S.forward c (S.diagram.owner e) else S.forward c (S.diagram.owner e)

def ownerTag (c : Placement) (flipAll : Bool) (e : Fin S.diagram.edgeCount) :
    TagEdge S.diagram :=
  (physicalSite c e (!orientedForward S c flipAll e),
    physicalSite c e (orientedForward S c flipAll e))

theorem physicalSite_eq_of_placed (c : Placement) (e f : Fin S.diagram.edgeCount)
    (b d : Bool) (h : S.diagram.placedVertex c e b=S.diagram.placedVertex c f d) :
    physicalSite c e b=physicalSite c f d := by
  have he := (S.siteEq c e f b d).2 h
  cases c
  · exact congrArg Sum.inl he
  · exact congrArg Sum.inr he

/-- Actual opposing twins cancel at the shared physical site tags, also
when all directions in a placement have been reversed by alignment. -/
theorem ownerTag_twin (c : Placement) (flipAll : Bool) (e : Fin S.diagram.edgeCount)
    (hn : S.overlap.twin (c,e)≠(c,e)) :
    ownerTag S c flipAll (S.overlap.twin (c,e)).2 =
      ((ownerTag S c flipAll e).2,(ownerTag S c flipAll e).1) := by
  let f := (S.overlap.twin (c,e)).2
  have hp : (S.overlap.twin (c,e)).1=c := S.overlap.samePlacement (c,e)
  have hflip := S.overlapForward (c,e) hn
  change S.overlap.flip (c,e)=
    (S.forward c (S.diagram.owner e)==S.forward c (S.diagram.owner f)) at hflip
  have h0 := S.overlap.coords (c,e) false hn
  have h1 := S.overlap.coords (c,e) true hn
  change S.diagram.placedVertex c e false=
    S.diagram.placedVertex (S.overlap.twin (c,e)).1 f
      (if S.overlap.flip (c,e) then !false else false) at h0
  change S.diagram.placedVertex c e true=
    S.diagram.placedVertex (S.overlap.twin (c,e)).1 f
      (if S.overlap.flip (c,e) then !true else true) at h1
  rw [hp] at h0 h1
  have ht0 := physicalSite_eq_of_placed S c e f _ _ h0
  have ht1 := physicalSite_eq_of_placed S c e f _ _ h1
  change ownerTag S c flipAll f=((ownerTag S c flipAll e).2,(ownerTag S c flipAll e).1)
  cases he : S.forward c (S.diagram.owner e) <;>
    cases hf : S.forward c (S.diagram.owner f) <;>
    cases flipAll <;>
    simp_all [ownerTag,orientedForward]

/-- Exact owner walks are at intrinsic edge ID level. The successor chain
is a genuine once-around walk, and the permutation asserts multiplicity. -/
structure OwnerWalks where
  order : Fin 3 → List (Fin S.diagram.edgeCount)
  start : Fin 3 → Fin S.diagram.edgeCount
  orderExact : ∀ i, (order i).Perm (ownerArcIndices S.diagram i)
  ownerExact : ∀ i e, e∈order i → S.diagram.owner e=i
  cycle : ∀ i, SuccessorChain S.diagram.next (start i) (start i) (order i)

theorem ownerTag_closed (J : OwnerWalks S) (c : Placement) (flipAll : Bool)
    (i : Fin 3) :
    (((J.order i).map (ownerTag S c flipAll)).map Prod.fst).Perm
      (((J.order i).map (ownerTag S c flipAll)).map Prod.snd) := by
  have h := successorChain_closed (J.cycle i) (fun e => physicalSite c e false)
  have ht : (J.order i).map (fun e => physicalSite c e true)=
      (J.order i).map (fun e => physicalSite c (S.diagram.next e) false) := by
    apply List.map_congr_left
    intro e _
    have hs := S.siteNext c e
    cases c
    · exact congrArg Sum.inl hs
    · exact congrArg Sum.inr hs
  rw [← ht] at h
  let f := if flipAll then !S.forward c i else S.forward c i
  have hF (e : Fin S.diagram.edgeCount) (he : e∈J.order i) :
      orientedForward S c flipAll e=f := by
    unfold orientedForward f
    rw [J.ownerExact i e he]
  have h0 : (((J.order i).map (ownerTag S c flipAll)).map Prod.fst)=
      (J.order i).map (fun e => physicalSite c e (!f)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    simp [ownerTag,hF e he]
  have h1 : (((J.order i).map (ownerTag S c flipAll)).map Prod.snd)=
      (J.order i).map (fun e => physicalSite c e f) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    simp [ownerTag,hF e he]
  rw [h0,h1]
  cases f
  · exact h.symm
  · exact h

end Tags

section First
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E} {Q : EndpointClasses C}
  {B : StripWords Q} (H : HolonomyData B)

def alignedFlip : Bool := decide (motionDet H.alignment≠1)
def reverseTargetSide : Bool := !alignedFlip H

def exteriorTagList (r : Fin 7) : List (TagEdge S.diagram) :=
  (E.sideOrder r).map fun i => (exteriorSite E i,exteriorSite E (E.next i))

def targetTagList (r : Fin 7) : List (TagEdge S.diagram) :=
  if reverseTargetSide H then (exteriorTagList (E:=E) r).reverse.map
    (fun e => (e.2,e.1)) else exteriorTagList (E:=E) r

/-- The outstanding actual boundary inventory is a finite permutation of
physical-site tags, not an area equality or a decoded witness. Internal
representatives must be actual nonfixed overlap occurrences. -/
structure FirstBoundaryInventory where
  paths : ExteriorSidePaths E
  owners : OwnerWalks S
  sourceReps : List (Fin S.diagram.edgeCount)
  targetReps : List (Fin S.diagram.edgeCount)
  sourceInternal : ∀ e∈sourceReps, S.overlap.twin (.source,e)≠(.source,e)
  targetInternal : ∀ e∈targetReps, S.overlap.twin (.target,e)≠(.target,e)
  sourcePartition :
    (join3List fun i => (owners.order i).map (ownerTag S .source false)).Perm
      (join3List (fun i => exteriorTagList (E:=E) (sourceRow i)) ++
        sourceReps.map (ownerTag S .source false) ++
        sourceReps.map (fun e => ownerTag S .source false (S.overlap.twin (.source,e)).2))
  targetPartition :
    (join3List fun i => (owners.order i).map (ownerTag S .target (alignedFlip H))).Perm
      (join4List (fun i => targetTagList H (targetRow i)) ++
        targetReps.map (ownerTag S .target (alignedFlip H)) ++
        targetReps.map (fun e => ownerTag S .target (alignedFlip H) (S.overlap.twin (.target,e)).2))

def separatedSite (x : CoordinateColumn S.diagram (2*E.m) → Zeta.realCyclotomic)
    (p : PhysicalSite S.diagram) : Coord :=
  ((x (.inl (p,0)) : ℝ),(x (.inl (p,1)) : ℝ))

def separatedMotion (A : CoordinateChart H)
    (x : CoordinateColumn S.diagram (2*E.m) → Zeta.realCyclotomic)
    (i : Fin 3) : AffineCoordinates :=
  ⟨A.linear i 0 0,A.linear i 0 1,A.linear i 1 0,A.linear i 1 1,
    x (.inr (.inl (i,0))),x (.inr (.inl (i,1)))⟩

theorem separatedMotion_det (A : CoordinateChart H)
    (x : CoordinateColumn S.diagram (2*E.m) → Zeta.realCyclotomic) (i : Fin 3) :
    (separatedMotion H A x i).det=motionDet ((D.motion i).trans H.alignment) := by
  simp only [separatedMotion,AffineCoordinates.det,A.linearExact]
  exact (Gamma.motionDet_coef _).symm

theorem separatedSite_affine (A : CoordinateChart H)
    (x : CoordinateColumn S.diagram (2*E.m) → Zeta.realCyclotomic)
    (hx : coordinateMatrix H A *ᵥ x=coordinateRhs0 H A)
    (e : Fin S.diagram.edgeCount) (b : Bool) :
    separatedSite (E:=E) (S:=S) x (physicalSite .target e b)=
      (separatedMotion H A x (S.diagram.owner e)).apply
        (separatedSite (E:=E) (S:=S) x (physicalSite .source e b)) := by
  apply Prod.ext
  · simpa only [separatedSite,separatedMotion,AffineCoordinates.apply,
      AffineCoordinates.lin,Fin.sum_univ_two] using separated_affine_row H A x hx e b 0
  · simpa only [separatedSite,separatedMotion,AffineCoordinates.apply,
      AffineCoordinates.lin,Fin.sum_univ_two] using separated_affine_row H A x hx e b 1

theorem aligned_forward (A : CoordinateChart H)
    (x : CoordinateColumn S.diagram (2*E.m) → Zeta.realCyclotomic)
    (e : Fin S.diagram.edgeCount) :
    orientedForward S .target (alignedFlip H) e=
      if (separatedMotion H A x (S.diagram.owner e)).det=1 then
        S.forward .source (S.diagram.owner e) else !S.forward .source (S.diagram.owner e) := by
  have hf := S.motionForward (S.diagram.owner e)
  rw [separatedMotion_det,Gamma.motionDet_trans]
  rcases Gamma.motionDet_sign (D.motion (S.diagram.owner e)) with hd|hd <;>
    rcases Gamma.motionDet_sign H.alignment with ha|ha <;>
    cases hs : S.forward .source (S.diagram.owner e) <;>
    cases ht : S.forward .target (S.diagram.owner e) <;>
    simp_all [orientedForward,alignedFlip]

def mapTagEdge {X : Type} (point : X → Coord) (e : X × X) : CoordEdge :=
  (point e.1,point e.2)

theorem separated_owner_transport (A : CoordinateChart H)
    (x : CoordinateColumn S.diagram (2*E.m) → Zeta.realCyclotomic)
    (hx : coordinateMatrix H A *ᵥ x=coordinateRhs0 H A)
    (J : OwnerWalks S) (i : Fin 3) :
    ((J.order i).map (ownerTag S .target (alignedFlip H))).map (mapTagEdge (separatedSite (E:=E) (S:=S) x)) =
      positiveTransport (separatedMotion H A x i)
        (((J.order i).map (ownerTag S .source false)).map (mapTagEdge (separatedSite (E:=E) (S:=S) x))) := by
  classical
  let M := separatedMotion H A x i
  have h (e : Fin S.diagram.edgeCount) (he : e∈J.order i) :
      mapTagEdge (separatedSite (E:=E) (S:=S) x) (ownerTag S .target (alignedFlip H) e)=
        if M.det=1 then
          (M.apply (separatedSite (E:=E) (S:=S) x (ownerTag S .source false e).1),
           M.apply (separatedSite (E:=E) (S:=S) x (ownerTag S .source false e).2))
        else
          (M.apply (separatedSite (E:=E) (S:=S) x (ownerTag S .source false e).2),
           M.apply (separatedSite (E:=E) (S:=S) x (ownerTag S .source false e).1)) := by
    have hf := aligned_forward H A x e
    have ho := J.ownerExact i e he
    have ha (b : Bool) := separatedSite_affine H A x hx e b
    rw [ho] at hf
    change orientedForward S .target (alignedFlip H) e=
      (if M.det=1 then S.forward .source i else !S.forward .source i) at hf
    have hs : orientedForward S .source false e=S.forward .source i := by
      change S.forward .source (S.diagram.owner e)=S.forward .source i
      rw [ho]
    rw [ho] at ha
    simp only [mapTagEdge,ownerTag]
    rw [hf,hs]
    by_cases hd : M.det=1 <;> cases hb : S.forward .source i <;>
      simp [hd,hb,ha,M]
  unfold positiveTransport
  by_cases hd : (separatedMotion H A x i).det=1
  · simp only [hd,if_true,List.map_map]
    apply List.map_congr_left
    intro e he
    simpa only [M,hd,if_true,Function.comp_def,mapTagEdge] using h e he
  · simp only [hd,if_false,List.map_map]
    apply List.map_congr_left
    intro e he
    simpa only [M,hd,if_false,Function.comp_def,mapTagEdge] using h e he

def separatedPoint (x : CoordinateColumn S.diagram (2*E.m) → Zeta.realCyclotomic)
    (i : Fin (2*E.m)) : Coord := separatedSite (E:=E) (S:=S) x (exteriorSite E i)

def separatedSides (A : CoordinateChart H)
    (x : CoordinateColumn S.diagram (2*E.m) → Zeta.realCyclotomic)
    (hx : coordinateMatrix H A *ᵥ x=coordinateRhs0 H A)
    (J : FirstBoundaryInventory H) : CollapsedSides := by
  have hhead (r : Fin 7) : J.paths.head r=A.tip r := by
    have he := (J.paths.headExact r).symm.trans (A.tipExact r)
    exact Option.some.inj he
  apply collapsedSidesOfPaths J.paths (separatedPoint (E:=E) (S:=S) x)
    (fun i => (x (.inr (.inr i)) : ℝ))
    (fun r => ((A.direction r 0 : ℝ),(A.direction r 1 : ℝ)))
    (reverseTargetSide H)
  · intro i
    apply Prod.ext
    · have he := separated_exterior_row H A x hx i 0
      simp only [separatedPoint,separatedSite,coordStep]
      linarith only [he]
    · have he := separated_exterior_row H A x hx i 1
      simp only [separatedPoint,separatedSite,coordStep]
      linarith only [he]
  · intro i
    have hr : (sourceRow i).val<3 := i.isLt
    apply Prod.ext
    · simp only [separatedPoint,separatedSite,hhead]
      rw [separated_tip_row H A x hx,if_pos hr,A.sourceTipExact _ _ hr]
      all_goals rfl
    · simp only [separatedPoint,separatedSite,hhead]
      rw [separated_tip_row H A x hx,if_pos hr,A.sourceTipExact _ _ hr]
      all_goals rfl
  · intro i
    have hr : ¬ (targetRow i).val<3 := by
      change ¬ i.val+3<3
      omega
    apply Prod.ext <;> simp [separatedPoint,separatedSite,hhead,separated_tip_row H A x hx,hr]

/-- The two tag-level boundary partitions are mapped into the separated
coordinates; opposing actual twins are proved to cancel, not assumed as
a scalar area equality. -/
def firstWitnessOfSeparated (A : CoordinateChart H)
    (x : CoordinateColumn S.diagram (2*E.m) → Zeta.realCyclotomic)
    (hx : coordinateMatrix H A *ᵥ x=coordinateRhs0 H A)
    (J : FirstBoundaryInventory H) : FirstAreaWitness where
  sides := separatedSides H A x hx J
  sourceCycles := fun i => ((J.owners.order i).map (ownerTag S .source false)).map
    (mapTagEdge (separatedSite (E:=E) (S:=S) x))
  targetCycles := fun i => ((J.owners.order i).map (ownerTag S .target (alignedFlip H))).map
    (mapTagEdge (separatedSite (E:=E) (S:=S) x))
  motion := separatedMotion H A x
  closed := by
    intro i
    have hp := (ownerTag_closed S J.owners .source false i).map (separatedSite (E:=E) (S:=S) x)
    simpa only [closedEdges,List.map_map,Function.comp_def,mapTagEdge] using hp
  detSign := fun i => by rw [separatedMotion_det]; exact Gamma.motionDet_sign _
  transport := by
    intro i
    rw [separated_owner_transport H A x hx J.owners i]
  sourceInternal := (J.sourceReps.map (ownerTag S .source false)).map (mapTagEdge (separatedSite (E:=E) (S:=S) x))
  targetInternal := (J.targetReps.map (ownerTag S .target (alignedFlip H))).map
    (mapTagEdge (separatedSite (E:=E) (S:=S) x))
  sourcePartition := by
    have hp := J.sourcePartition.map (mapTagEdge (separatedSite (E:=E) (S:=S) x))
    have ht : J.sourceReps.map (fun e => ownerTag S .source false (S.overlap.twin (.source,e)).2)=
        (J.sourceReps.map (ownerTag S .source false)).map (fun e => (e.2,e.1)) := by
      rw [List.map_map]
      exact List.map_congr_left (fun e he => ownerTag_twin S .source false e (J.sourceInternal e he))
    rw [ht] at hp
    simpa [joinThree,join3List,separatedSides,collapsedSidesOfPaths,chainEdges,
      exteriorTagList,separatedPoint,List.map_map,mapTagEdge,Function.comp_def] using hp
  targetPartition := by
    have hp := J.targetPartition.map (mapTagEdge (separatedSite (E:=E) (S:=S) x))
    have ht : J.targetReps.map
        (fun e => ownerTag S .target (alignedFlip H) (S.overlap.twin (.target,e)).2)=
        (J.targetReps.map (ownerTag S .target (alignedFlip H))).map (fun e => (e.2,e.1)) := by
      rw [List.map_map]
      exact List.map_congr_left (fun e he =>
        ownerTag_twin S .target (alignedFlip H) e (J.targetInternal e he))
    rw [ht] at hp
    cases h : reverseTargetSide H <;>
      simpa [joinThree,joinFour,join3List,join4List,separatedSides,collapsedSidesOfPaths,
        chainEdges,exteriorTagList,targetTagList,separatedPoint,List.map_map,List.map_reverse,
        mapTagEdge,Function.comp_def,h] using hp

/-- Exact fixed-coordinate encoding from the actual geometric row inputs
and actual boundary tag inventory. No separated-area hypothesis appears. -/
def firstEncodingOfBoundary (A : CoordinateChart H) (shift : Plane)
    (hstep : ∀ i j, chartPoint H shift (E.next i) j-chartPoint H shift i j =
      (A.direction (E.side i) j : ℝ)*E.length i)
    (htip : ∀ r j, chartPoint H shift (A.tip r) j =
      if r.val<3 then (A.sourceTip r j : ℝ) else equalAreaSide*(A.targetTipUnit r j : ℝ))
    (J : FirstBoundaryInventory H) : ActualCoordinateEncoding H where
  chart := A
  shift := shift
  actual := actualCoordinateVector H shift
  sourceValue := fun _ _ => rfl
  targetValue := fun _ _ => rfl
  translationValue := fun _ _ => rfl
  stepValue := fun _ => rfl
  actualSolves := coordinate_actual_solves H A shift hstep htip
  decode := fun x hx => firstWitnessOfSeparated H A x hx J

theorem first_area_of_boundary (A : CoordinateChart H) (shift : Plane)
    (hstep : ∀ i j, chartPoint H shift (E.next i) j-chartPoint H shift i j =
      (A.direction (E.side i) j : ℝ)*E.length i)
    (htip : ∀ r j, chartPoint H shift (A.tip r) j =
      if r.val<3 then (A.sourceTip r j : ℝ) else equalAreaSide*(A.targetTipUnit r j : ℝ))
    (J : FirstBoundaryInventory H) : False :=
  first_area_from_actual_system H (firstEncodingOfBoundary H A shift hstep htip J)

end First
end CurvedDudeney.Epsilon
