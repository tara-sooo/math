import CurvedDudeney.ArcGeometry

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta
open scoped BigOperators

/-- Direction in normalized coordinates. The scalar may be zero. -/
def ChordKDirection (K : Subfield ℝ) (u v : Point) : Prop :=
  ∃ (t : ℝ) (a b : K), v.1-u.1 = t*(a : ℝ) ∧ v.2-u.2 = t*(b : ℝ)

theorem ChordKDirection.reverse {K : Subfield ℝ} {u v : Point}
    (h : ChordKDirection K u v) : ChordKDirection K v u := by
  obtain ⟨t,a,b,hx,hy⟩ := h
  refine ⟨-t,a,b,?_,?_⟩
  · rw [neg_mul,← hx]; ring
  · rw [neg_mul,← hy]; ring

theorem normalized_chord_direction {K : Subfield ℝ} {u v : Plane}
    (h : KDirection K (v-u)) :
    ChordKDirection K (normalizedPoint u) (normalizedPoint v) := by
  obtain ⟨t,w,hw,_,hm⟩ := h
  have h0 := congrArg (fun x : Plane => x 0) hw
  have h1 := congrArg (fun x : Plane => x 1) hw
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at h0 h1
  refine ⟨t/equalAreaSide,⟨w 0,hm 0⟩,⟨w 1,hm 1⟩,?_,?_⟩
  · change v 0 / equalAreaSide - u 0 / equalAreaSide = (t/equalAreaSide)*w 0
    rw [← sub_div,h0]
    ring
  · change v 1 / equalAreaSide - u 1 / equalAreaSide = (t/equalAreaSide)*w 1
    rw [← sub_div,h1]
    ring

theorem flat_of_chordLine {K : Subfield ℝ} {u v p q : Point}
    (h : ChordKDirection K u v) (hp : ChordLine u v p) (hq : ChordLine u v q) :
    FlatOver K u p q := by
  obtain ⟨s,a,b,hx,hy⟩ := h
  obtain ⟨t,hpx,hpy⟩ := hp
  obtain ⟨r,hqx,hqy⟩ := hq
  refine ⟨t*s,r*s,a,b,?_,?_,?_,?_⟩
  · rw [hpx,hx]; ring
  · rw [hpy,hy]; ring
  · rw [hqx,hx]; ring
  · rw [hqy,hy]; ring

theorem chordLine_potential {K : Subfield ℝ} (l : ℝ →ₗ[K] K) {u v p q : Point}
    (h : ChordKDirection K u v) (hp : ChordLine u v p) (hq : ChordLine u v q) :
    projectedDet l p q = projectedDet l u q - projectedDet l u p := by
  linarith only [flat_removal l u p q (flat_of_chordLine h hp hq)]

theorem endpointChain_potential {K : Subfield ℝ} (l : ℝ →ₗ[K] K)
    {p q : Point} {es : List DirectedEdge} (C : EndpointChain p q es)
    (f : Point → ℝ) (h : ∀ e ∈ es, projectedDet l e.1 e.2 = f e.2 - f e.1) :
    edgeSum l es = f q - f p := by
  induction C with
  | nil p => simp [edgeSum]
  | cons p q r es C ih =>
    have he := h (p,q) (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    simp only [edgeSum,List.map_cons,List.sum_cons] at ht ⊢
    rw [he,ht]
    ring

/-- Direct telescoping; projected endpoints may coincide. -/
theorem endpointChain_collinear {K : Subfield ℝ} (l : ℝ →ₗ[K] K)
    {u v : Point} {es : List DirectedEdge} (C : EndpointChain u v es)
    (h : ChordKDirection K u v)
    (hl : ∀ e ∈ es, ChordLine u v e.1 ∧ ChordLine u v e.2) :
    edgeSum l es = projectedDet l u v := by
  have hp := endpointChain_potential l C (projectedDet l u)
    (fun e he => chordLine_potential l h (hl e he).1 (hl e he).2)
  have hz : projectedDet l u u = 0 := by simp only [projectedDet,det]; ring
  rw [hz,sub_zero] at hp
  exact hp

theorem endpointChain_single {K : Subfield ℝ} (l : ℝ →ₗ[K] K)
    {u v : Point} {e : DirectedEdge} (C : EndpointChain u v [e]) :
    edgeSum l [e] = projectedDet l u v := by
  cases C with
  | cons p q r es C =>
    cases C
    simp [edgeSum]

private theorem map_eq_on {α β : Type} (xs : List α) (f g : α → β)
    (h : ∀ a ∈ xs, f a = g a) : xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons]
    rw [h a (by simp),ih (fun b hb => h b (by simp [hb]))]

private theorem sum_map_neg_real {α : Type} (xs : List α) (f : α → ℝ) :
    (xs.map (fun x => -f x)).sum = -(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem sum_filter_split {α : Type} (xs : List α)
    (p : α → Bool) (f : α → ℝ) :
    (xs.map f).sum = ((xs.filter p).map f).sum +
      (xs.map (fun a => if p a then 0 else f a)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases h : p a <;> simp [h,ih] <;> ring

/-- Cancel actual paired atoms by the supplied involution. No ordering
of internal pairs, coordinate quotient or rewrite derivation is required. -/
theorem cancel_atom_twins {K : Subfield ℝ} (l : ℝ →ₗ[K] K)
    {n : ℕ} (twin : Fin n → Fin n) (ht : Function.Involutive twin)
    (edge : Fin n → DirectedEdge)
    (hr : ∀ i, twin i ≠ i → edge (twin i) = ((edge i).2,(edge i).1)) :
    edgeSum l ((List.finRange n).map edge) =
      edgeSum l (((List.finRange n).filter (fun i => twin i == i)).map edge) := by
  classical
  let xs := List.finRange n
  let E : Equiv.Perm (Fin n) := ⟨twin,twin,ht,ht⟩
  let f : Fin n → ℝ := fun i => projectedDet l (edge i).1 (edge i).2
  let g : Fin n → ℝ := fun i => if twin i == i then 0 else f i
  have hn (i : Fin n) : g (E i) = -g i := by
    change g (twin i) = -g i
    by_cases he : twin i = i
    · simp [g,he]
    · have ht' : twin (twin i) ≠ twin i := by rw [ht i]; exact Ne.symm he
      simp only [g,beq_iff_eq,if_neg he,if_neg ht']
      change projectedDet l (edge (twin i)).1 (edge (twin i)).2 =
        -projectedDet l (edge i).1 (edge i).2
      rw [hr i he]
      simp only [projectedDet,det]
      ring
  have hp := ((Equiv.Perm.map_finRange_perm E).map g).sum_eq
  simp only [List.map_map,Function.comp_def] at hp
  change (xs.map (fun i => g (E i))).sum = (xs.map g).sum at hp
  rw [map_eq_on xs _ _ (fun i _ => hn i),sum_map_neg_real] at hp
  have hz : (xs.map g).sum = 0 := by linarith only [hp]
  have hh := sum_filter_split xs (fun i => twin i == i) f
  change (xs.map f).sum = ((xs.filter (fun i => twin i == i)).map f).sum + (xs.map g).sum at hh
  rw [hz,add_zero] at hh
  simpa only [edgeSum,List.map_map,Function.comp_def,xs,f] using hh

theorem edgeSum_perm {K : Subfield ℝ} (l : ℝ →ₗ[K] K)
    {es fs : List DirectedEdge} (h : es.Perm fs) :
    edgeSum l es = edgeSum l fs :=
  (h.map (fun e : DirectedEdge => projectedDet l e.1 e.2)).sum_eq

/-- Finite sum regrouping over a list partition of actual indices. -/
theorem edgeSum_grouped {K : Subfield ℝ} (l : ℝ →ₗ[K] K)
    {α β : Type} (xs : List α) (parts : α → List β)
    (edge : β → DirectedEdge) (parent : α → DirectedEdge)
    (h : ∀ a ∈ xs, edgeSum l ((parts a).map edge) =
      projectedDet l (parent a).1 (parent a).2) :
    edgeSum l ((xs.flatMap parts).map edge) = edgeSum l (xs.map parent) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.map_append,edgeSum_append,List.map_cons]
    rw [h a (by simp),ih (fun b hb => h b (by simp [hb]))] <;> rfl

theorem exterior_chord_direction (K : Subfield ℝ) (hs : Real.sqrt 3 ∈ K)
    (c : Placement) (j : Fin (exteriorEdges c).length) :
    ChordKDirection K ((exteriorEdges c).get j).1 ((exteriorEdges c).get j).2 := by
  let s : K := ⟨Real.sqrt 3,hs⟩
  cases c with
  | source =>
    change Fin 3 at j
    fin_cases j
    · exact ⟨UnitSquareSide,1,0,by simp [exteriorEdges,triangleEdges],by simp [exteriorEdges,triangleEdges]⟩
    · refine ⟨UnitSquareSide/2,-1,s,?_,?_⟩ <;> (simp [exteriorEdges,triangleEdges,s]; ring)
    · refine ⟨UnitSquareSide/2,-1,-s,?_,?_⟩ <;> (simp [exteriorEdges,triangleEdges,s]; ring)
  | target =>
    change Fin 4 at j
    fin_cases j
    · exact ⟨1,1,0,by norm_num [exteriorEdges,squareEdges],by norm_num [exteriorEdges,squareEdges]⟩
    · exact ⟨1,0,1,by norm_num [exteriorEdges,squareEdges],by norm_num [exteriorEdges,squareEdges]⟩
    · exact ⟨-1,1,0,by norm_num [exteriorEdges,squareEdges],by norm_num [exteriorEdges,squareEdges]⟩
    · exact ⟨-1,0,1,by norm_num [exteriorEdges,squareEdges],by norm_num [exteriorEdges,squareEdges]⟩

def rawSum {K : Subfield ℝ} (l : ℝ →ₗ[K] K) {D : Three} {I : Incidence D}
    {F : Skeleton I} (B : FiniteBoundary F) (forward : Placement → Fin 3 → Bool)
    (c : Placement) : ℝ :=
  edgeSum l ((List.finRange (B.rawCount c)).map (rawAtomEdge B forward c))

def chordSum {K : Subfield ℝ} (l : ℝ →ₗ[K] K) {D : Three}
    (G : RetainedDiagram D) (forward : Placement → Fin 3 → Bool) (c : Placement) : ℝ :=
  edgeSum l ((allArcIndices G).map (arcChord G forward c))

theorem raw_parent_balance {K : Subfield ℝ} (l : ℝ →ₗ[K] K) {D : Three} {I : Incidence D}
    {F : Skeleton I} {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    {P : ArcDiagramProvenance B G O} (A : RawAtomOrder P) (h : DirectionControl K G)
    (c : Placement) (e : Fin G.edgeCount) :
    edgeSum l ((A.parentAtoms c e).map (rawAtomEdge B P.forward c)) =
      projectedDet l (arcChord G P.forward c e).1 (arcChord G P.forward c e).2 := by
  by_cases hm : 1 < (A.parentAtoms c e).length
  · have hd := normalized_chord_direction (h.2 c _ (A.multiPass c e hm))
    have hd' : ChordKDirection K (arcChord G P.forward c e).1 (arcChord G P.forward c e).2 := by
      cases hf : P.forward c (G.owner e)
      · simpa [arcChord,hf] using hd.reverse
      · simpa [arcChord,hf] using hd
    apply endpointChain_collinear l (A.parentChain c e) hd'
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact ⟨A.parentLine c e hm i hi false,A.parentLine c e hm i hi true⟩
  · have hn := A.parentNonempty c e
    cases he : A.parentAtoms c e with
    | nil => exact (hn he).elim
    | cons a as =>
      cases as with
      | nil =>
        have hc' : EndpointChain (arcChord G P.forward c e).1
            (arcChord G P.forward c e).2 [rawAtomEdge B P.forward c a] := by
          simpa only [he,List.map_cons,List.map_nil] using A.parentChain c e
        exact endpointChain_single l hc'
      | cons b bs =>
        rw [he] at hm
        simp at hm

theorem raw_to_retained {K : Subfield ℝ} (l : ℝ →ₗ[K] K) {D : Three} {I : Incidence D}
    {F : Skeleton I} {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    {P : ArcDiagramProvenance B G O} (A : RawAtomOrder P) (h : DirectionControl K G)
    (c : Placement) : rawSum l B P.forward c = chordSum l G P.forward c := by
  unfold rawSum chordSum
  rw [← edgeSum_perm l ((A.parentPerm c).map (rawAtomEdge B P.forward c))]
  exact edgeSum_grouped l _ _ _ _ (fun e _ => raw_parent_balance l A h c e)

theorem raw_to_exterior {K : Subfield ℝ} (l : ℝ →ₗ[K] K) (hs : Real.sqrt 3 ∈ K)
    {D : Three} {I : Incidence D} {F : Skeleton I} {B : FiniteBoundary F}
    {G : RetainedDiagram D} {O : Overlap G} {P : ArcDiagramProvenance B G O}
    (A : RawAtomOrder P) (c : Placement) :
    rawSum l B P.forward c = edgeSum l (exteriorEdges c) := by
  unfold rawSum
  rw [cancel_atom_twins l (B.twin c) (B.twinInvolution c) _ (A.rawTwinReverse c)]
  rw [← edgeSum_perm l ((A.outerPerm c).map (rawAtomEdge B P.forward c))]
  have he := edgeSum_grouped l (List.finRange (exteriorEdges c).length)
    (A.outerAtoms c) (rawAtomEdge B P.forward c) (exteriorEdges c).get (by
      intro j _
      apply endpointChain_collinear l (A.outerChain c j) (exterior_chord_direction K hs c j)
      intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      exact ⟨A.outerLine c j i hi false,A.outerLine c j i hi true⟩)
  rw [he]
  cases c <;> rfl

def ownerChordCycle {D : Three} (G : RetainedDiagram D)
    (forward : Placement → Fin 3 → Bool) (c : Placement) (i : Fin 3) :
    List DirectedEdge :=
  (ownerArcIndices G i).map (arcChord G forward c)

theorem chordSum_cycles {K : Subfield ℝ} (l : ℝ →ₗ[K] K) {D : Three}
    (G : RetainedDiagram D) (forward : Placement → Fin 3 → Bool) (c : Placement) :
    chordSum l G forward c = edgeSum l (joinCycles (ownerChordCycle G forward c)) := by
  simp only [chordSum,allArcIndices,List.map_append,joinCycles,ownerChordCycle]

theorem ownerChordCycle_target {K : Subfield ℝ} {D : Three} {I : Incidence D}
    {F : Skeleton I} {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : ArcDiagramProvenance B G O) (h : DirectionControl K G) (i : Fin 3) :
    ownerChordCycle G P.forward .target i =
      (directionAffine K G h i).transport (retainedCycle G (P.forward .source) i) := by
  classical
  let A := directionAffine K G h i
  have hd : A.determinant = motionDet (D.motion i) := by
    simp [A,directionAffine,AffineK.determinant,affineOfMotion,CurvedDudeney.motionDet,unitVec]
    <;> ring
  have hm (e : Fin G.edgeCount) (b : Bool) (he : G.owner e = i) :
      A.apply (normalizedPoint (G.placedVertex .source e b)) =
        normalizedPoint (G.placedVertex .target e b) := by
    rw [(G.coordinates e b).1,(G.coordinates e b).2,he]
    exact affineOfMotion_actual K (D.motion i) _ _
  change ownerChordCycle G P.forward .target i = A.transport (retainedCycle G (P.forward .source) i)
  by_cases hdet : A.determinant = 1
  · have hf := ((P.motionForward i).2 (hd.symm.trans hdet)).symm
    unfold ownerChordCycle AffineK.transport
    rw [if_pos hdet]
    change (ownerArcIndices G i).map _ =
      ((ownerArcIndices G i).map (arcChord G P.forward .source)).map _
    simp only [List.map_map,Function.comp_def]
    apply map_eq_on
    intro e he
    have ho : G.owner e = i := by
      simpa only [beq_iff_eq] using (List.mem_filter.mp he).2
    have h₁ := hm e (!P.forward .source i) ho
    have h₂ := hm e (P.forward .source i) ho
    simp only [arcChord,ho,hf,h₁,h₂]
  · have hn : P.forward .source i ≠ P.forward .target i := by
      intro hh
      exact hdet (hd.trans ((P.motionForward i).1 hh))
    have hf : P.forward .target i = !P.forward .source i := by
      cases h₁ : P.forward .source i <;> cases h₂ : P.forward .target i <;> simp_all
    unfold ownerChordCycle AffineK.transport
    rw [if_neg hdet]
    change (ownerArcIndices G i).map _ =
      (((ownerArcIndices G i).map (arcChord G P.forward .source)).map _).map _
    simp only [List.map_map,Function.comp_def]
    apply map_eq_on
    intro e he
    have ho : G.owner e = i := by
      simpa only [beq_iff_eq] using (List.mem_filter.mp he).2
    have h₁ := hm e (!P.forward .source i) ho
    have h₂ := hm e (P.forward .source i) ho
    simp only [arcChord,ho,hf,Bool.not_not,h₁,h₂]

theorem chordSum_congruent {K : Subfield ℝ} (l : ℝ →ₗ[K] K) {D : Three} {I : Incidence D}
    {F : Skeleton I} {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : ArcDiagramProvenance B G O) (h : DirectionControl K G) :
    chordSum l G P.forward .source = chordSum l G P.forward .target := by
  rw [chordSum_cycles,chordSum_cycles]
  simp only [joinCycles,edgeSum_append,ownerChordCycle_target P h]
  rw [transport_preserves (directionAffine K G h 0) l _ (retainedCycle_closed G _ 0)
      (affineOfMotion_detSign K (D.motion 0) _),
    transport_preserves (directionAffine K G h 1) l _ (retainedCycle_closed G _ 1)
      (affineOfMotion_detSign K (D.motion 1) _),
    transport_preserves (directionAffine K G h 2) l _ (retainedCycle_closed G _ 2)
      (affineOfMotion_detSign K (D.motion 2) _)]
  have he (i : Fin 3) : ownerChordCycle G P.forward .source i =
      retainedCycle G (P.forward .source) i := by
    unfold ownerChordCycle retainedCycle ownerArcIndices
    apply map_eq_on
    intro e hm
    have ho : G.owner e = i := by
      simpa only [beq_iff_eq] using (List.mem_filter.mp hm).2
    simp only [arcChord,ho]
  simp only [he]

theorem outerSum_contradiction (K : Subfield ℝ) (B : ℝ)
    (hB : B ∉ K) (hs : Real.sqrt 3 ∈ K)
    (hcongr : ∀ l : ℝ →ₗ[K] K, edgeSum l (triangleEdges B) = edgeSum l squareEdges) : False := by
  obtain ⟨l, h1, hB1⟩ := exists_projection K B hB
  have p1 : project l 1 = 0 := by simp [project, h1]
  have pB : project l B = 1 := by simp [project, hB1]
  let half : K := (2 : K)⁻¹
  let s : K := ⟨Real.sqrt 3, hs⟩
  have hh : (half : ℝ) = 1 / 2 := by
    change (2 : ℝ)⁻¹ = 1 / 2
    norm_num
  have hhalf : project l (B / 2) = 1 / 2 := by
    calc
      project l (B / 2) = project l ((half : ℝ) * B) := by rw [hh]; ring_nf
      _ = _ := by rw [project_mul, hh, pB, mul_one]
  have hheight : project l (Real.sqrt 3 * B / 2) = Real.sqrt 3 / 2 := by
    calc
      project l (Real.sqrt 3 * B / 2) =
          project l ((s : ℝ) * (B / 2)) := by congr 1; ring
      _ = _ := by rw [project_mul, hhalf]; change Real.sqrt 3 * (1/2) = _; ring
  have he := hcongr l
  simp [edgeSum, triangleEdges, squareEdges, projectedDet, projectedPoint, det,
    p1, pB, hhalf, hheight] at he


/-- R5 field obstruction directly from actual atom sums. No rewrite,
tagged path, Events, Admissible or generator plan is an input. -/
theorem projection_contradiction_arcs {K : Subfield ℝ} {D : Three} {I : Incidence D}
    {F : Skeleton I} {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    {P : ArcDiagramProvenance B G O} (A : RawAtomOrder P)
    (h : DirectionControl K G) (hK : FieldObstruction K) : False := by
  apply outerSum_contradiction K UnitSquareSide hK.1 hK.2
  intro l
  have hs := (raw_to_exterior l hK.2 A .source).symm.trans (raw_to_retained l A h .source)
  have ht := (raw_to_retained l A h .target).symm.trans (raw_to_exterior l hK.2 A .target)
  exact hs.trans ((chordSum_congruent l P h).trans ht)

end CurvedDudeney.Zeta
