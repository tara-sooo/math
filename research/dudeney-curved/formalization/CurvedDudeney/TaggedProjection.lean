import CurvedDudeney.ProjectionAPI
import CurvedDudeney.FiniteGeometry

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney
open Set

/-- Tagged algebraic edge. Tags are raw occurrence IDs, not coordinates. -/
structure TaggedEdge (Raw : Type) where
  tags : List Raw
  edge : Zeta.DirectedEdge

/-- Every flat merge preserves the full tag list; a twin cancellation
requires the corresponding actual raw matching. Forgetting the tags is
sound for the already-proved projected determinant theorem. -/
inductive TaggedRewrite {Raw : Type} (K : Subfield ℝ)
    (flatAllowed : List Raw → List Raw → Zeta.Point → Zeta.Point → Zeta.Point → Prop)
    (twinAllowed : Raw → Raw → Zeta.Point → Zeta.Point → Prop) :
    List (TaggedEdge Raw) → List (TaggedEdge Raw) → Prop
  | refl (es : List (TaggedEdge Raw)) : TaggedRewrite K flatAllowed twinAllowed es es
  | trans {es fs gs : List (TaggedEdge Raw)} :
      TaggedRewrite K flatAllowed twinAllowed es fs →
      TaggedRewrite K flatAllowed twinAllowed fs gs →
      TaggedRewrite K flatAllowed twinAllowed es gs
  | perm {es fs : List (TaggedEdge Raw)} :
      es.Perm fs → TaggedRewrite K flatAllowed twinAllowed es fs
  | flat (pre post : List (TaggedEdge Raw)) (a b : List Raw) (v w z : Zeta.Point) :
      flatAllowed a b v w z → Zeta.FlatOver K v w z →
      TaggedRewrite K flatAllowed twinAllowed
        (pre ++ ⟨a,(v,w)⟩ :: ⟨b,(w,z)⟩ :: post)
        (pre ++ ⟨a++b,(v,z)⟩ :: post)
  | split (pre post : List (TaggedEdge Raw)) (a b : List Raw) (v w z : Zeta.Point) :
      flatAllowed a b v w z → Zeta.FlatOver K v w z →
      TaggedRewrite K flatAllowed twinAllowed
        (pre ++ ⟨a++b,(v,z)⟩ :: post)
        (pre ++ ⟨a,(v,w)⟩ :: ⟨b,(w,z)⟩ :: post)
  | twin (pre post : List (TaggedEdge Raw)) (a b : Raw) (v w : Zeta.Point) :
      twinAllowed a b v w →
      TaggedRewrite K flatAllowed twinAllowed
        (pre ++ ⟨[a],(v,w)⟩ :: ⟨[b],(w,v)⟩ :: post) (pre ++ post)

theorem TaggedRewrite.erase {Raw : Type} {K : Subfield ℝ}
    {fa : List Raw → List Raw → Zeta.Point → Zeta.Point → Zeta.Point → Prop}
    {ta : Raw → Raw → Zeta.Point → Zeta.Point → Prop} {es fs : List (TaggedEdge Raw)}
    (h : TaggedRewrite K fa ta es fs) :
    Zeta.EdgeRewrite K (es.map TaggedEdge.edge) (fs.map TaggedEdge.edge) := by
  induction h with
  | refl es => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | perm h => exact .perm (h.map TaggedEdge.edge)
  | flat pre post a b v w z _ hf =>
    simpa only [List.map_append, List.map_cons, TaggedEdge.edge] using
      (Zeta.EdgeRewrite.flat (K := K) (pre.map TaggedEdge.edge)
        (post.map TaggedEdge.edge) v w z hf)
  | split pre post a b v w z _ hf =>
    apply Zeta.EdgeRewrite.symm
    simpa only [List.map_append, List.map_cons, TaggedEdge.edge] using
      (Zeta.EdgeRewrite.flat (K := K) (pre.map TaggedEdge.edge)
        (post.map TaggedEdge.edge) v w z hf)
  | twin pre post a b v w _ =>
    simpa only [List.map_append, List.map_cons, TaggedEdge.edge] using
      (Zeta.EdgeRewrite.twin (K := K) (pre.map TaggedEdge.edge)
        (post.map TaggedEdge.edge) v w)

abbrev RawToken {D : Three} {I : Incidence D} {F : Skeleton I}
    (B : FiniteBoundary F) (c : Placement) := Fin (B.rawCount c) × ℕ

def physicalEdge {D : Three} (G : RetainedDiagram D)
    (c : Placement) (forward : Fin 3 → Bool) (e : Fin G.edgeCount) :
    Zeta.DirectedEdge :=
  (Zeta.normalizedPoint (G.placedVertex c e (!forward (G.owner e))),
   Zeta.normalizedPoint (G.placedVertex c e (forward (G.owner e))))

/-- Raw path pieces in a single placement, including the subdivisions of
selected carriers and the unchanged formal whole-residual paths. -/
structure RawProjectionData {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : RetainedProvenance B G O) (c : Placement) where
  path : Fin (B.rawCount c) → List Zeta.DirectedEdge
  pathNonempty : ∀ i, (path i).length > 0
  rawForward : Fin (B.rawCount c) → Bool
  firstActual : ∀ i e, (path i).head? = some e →
    e.1 = Zeta.normalizedPoint (Beta.placementMotion D c (B.raw c i).owner
      (Beta.arcEnd (B.raw c i).arc (!rawForward i)))
  lastActual : ∀ i e, (path i).getLast? = some e →
    e.2 = Zeta.normalizedPoint (Beta.placementMotion D c (B.raw c i).owner
      (Beta.arcEnd (B.raw c i).arc (rawForward i)))
  consecutive : ∀ i e f, (e,f) ∈ (path i).zip (path i).tail → e.2 = f.1
  selectedStraight : ∀ i, B.selected (B.parent c i) = true → (path i).length = 1
  residualPath : ∀ i, B.selected (B.parent c i) = false →
    path i = ((if P.forward c (B.raw c i).owner then P.parentPath (B.parent c i)
      else (P.parentPath (B.parent c i)).reverse).map (physicalEdge G c (P.forward c)))
  pairedPath : ∀ i, B.twin c i ≠ i →
    path (B.twin c i) = ((path i).reverse.map fun e => (e.2,e.1))
  /-- Tags for every original retained occurrence, in physical order. -/
  edgeOrder : List (Fin G.edgeCount)
  edgeOrderExact : edgeOrder.Perm (List.finRange G.edgeCount)
  tags : Fin G.edgeCount → List (RawToken B c)
  tagsNonempty : ∀ e, (tags e).length > 0
  tagsExact : (edgeOrder.flatMap tags).Perm
    ((List.finRange (B.rawCount c)).flatMap fun i =>
      (List.range (path i).length).map fun n => (i,n))
  tagParent : ∀ e a, a ∈ tags e → B.parent c a.1 = P.edgeParent e
  tagBounds : ∀ e a, a ∈ tags e → a.2 < (path a.1).length
  tagFirst : ∀ e a s, (tags e).head? = some a → (path a.1)[a.2]? = some s →
    s.1 = (physicalEdge G c (P.forward c) e).1
  tagLast : ∀ e a s, (tags e).getLast? = some a → (path a.1)[a.2]? = some s →
    s.2 = (physicalEdge G c (P.forward c) e).2
  tagConsecutive : ∀ e a b s t, (a,b) ∈ (tags e).zip (tags e).tail →
    (path a.1)[a.2]? = some s → (path b.1)[b.2]? = some t → s.2 = t.1
  residualAtomic : ∀ e, B.selected (P.edgeParent e) = false →
    ∃ a, tags e = [a] ∧ (path a.1)[a.2]? = some (physicalEdge G c (P.forward c) e)

def RawProjectionData.tagged {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    {P : RetainedProvenance B G O} {c : Placement} (A : RawProjectionData P c) :
    List (TaggedEdge (RawToken B c)) :=
  A.edgeOrder.map fun e => ⟨A.tags e, physicalEdge G c (P.forward c) e⟩

/-- A cancelled raw twin is an actual whole match with the reverse path
index. Coordinate equality alone is insufficient. -/
def RawProjectionData.TwinAllowed {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    {P : RetainedProvenance B G O} {c : Placement} (A : RawProjectionData P c)
    (a b : RawToken B c) (v w : Zeta.Point) : Prop :=
  (A.path a.1)[a.2]? = some (v,w) ∧ (A.path b.1)[b.2]? = some (w,v) ∧
  B.twin c a.1 = b.1 ∧ a.1 ≠ b.1 ∧
  a.2 < (A.path a.1).length ∧ b.2 < (A.path b.1).length ∧
  a.2 + b.2 + 1 = (A.path a.1).length

def RawProjectionData.IsTaggedPath {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    {P : RetainedProvenance B G O} {c : Placement} (A : RawProjectionData P c)
    (ts : List (RawToken B c)) (v w : Zeta.Point) : Prop :=
  (∃ a b : RawToken B c, ∃ e f : Zeta.DirectedEdge,
    ts.head? = some a ∧ ts.getLast? = some b ∧
    (A.path a.1)[a.2]? = some e ∧ (A.path b.1)[b.2]? = some f ∧
    e.1 = v ∧ f.2 = w) ∧
  (∀ a b e f, (a,b) ∈ ts.zip ts.tail →
    (A.path a.1)[a.2]? = some e → (A.path b.1)[b.2]? = some f → e.2 = f.1)

/-- Only an actual selected pass carrier or a genuine outer polygon side
allows a flat rewrite. All the raw tags involved have that provenance.
The K-direction hypothesis is an additional premise of TaggedRewrite.flat. -/
def RawProjectionData.FlatAllowed {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    {P : RetainedProvenance B G O} {c : Placement} (A : RawProjectionData P c)
    (a b : List (RawToken B c)) (v w z : Zeta.Point) : Prop :=
  A.IsTaggedPath a v w ∧ A.IsTaggedPath b w z ∧
  (∀ t ∈ a ++ b, t.2 < (A.path t.1).length) ∧
  ∃ x y q : Plane, v = Zeta.normalizedPoint x ∧
    w = Zeta.normalizedPoint y ∧ z = Zeta.normalizedPoint q ∧
    ((∃ j, B.selected j = true ∧ y ∈ G.genuinePass c ∧
        x ∈ Beta.arcPhysical c (B.arc j) ∧
        y ∈ Beta.arcPhysical c (B.arc j) ∧ q ∈ Beta.arcPhysical c (B.arc j) ∧
        ∀ t ∈ a ++ b, B.parent c t.1 = j) ∨
      (∃ r, OnExteriorRow c r x ∧ OnExteriorRow c r y ∧ OnExteriorRow c r q ∧
        ∀ t ∈ a ++ b, B.twin c t.1 = t.1 ∧
          Beta.arcPhysical c (B.raw c t.1) ⊆ {p | OnExteriorRow c r p}))

/-- Extension of the old rewrite calculus. Old singleton proofs remain
usable via legacy. Bundle cancellation has a separate actual authorization. -/
inductive BundledRewrite {R : Type} (K : Subfield ℝ)
    (fa : List R → List R → Zeta.Point → Zeta.Point → Zeta.Point → Prop)
    (ta : R → R → Zeta.Point → Zeta.Point → Prop)
    (ba : List R → List R → Zeta.Point → Zeta.Point → Prop) :
    List (TaggedEdge R) → List (TaggedEdge R) → Prop
  | legacy {es fs} : TaggedRewrite K fa ta es fs → BundledRewrite K fa ta ba es fs
  | trans {es fs gs} : BundledRewrite K fa ta ba es fs →
      BundledRewrite K fa ta ba fs gs → BundledRewrite K fa ta ba es gs
  | twinBundle (pre post : List (TaggedEdge R)) (a b : List R) (v w : Zeta.Point) :
      ba a b v w →
      BundledRewrite K fa ta ba
        (pre ++ ⟨a,(v,w)⟩ :: ⟨b,(w,v)⟩ :: post) (pre ++ post)

theorem BundledRewrite.erase {R : Type} {K : Subfield ℝ}
    {fa : List R → List R → Zeta.Point → Zeta.Point → Zeta.Point → Prop}
    {ta : R → R → Zeta.Point → Zeta.Point → Prop}
    {ba : List R → List R → Zeta.Point → Zeta.Point → Prop}
    {es fs : List (TaggedEdge R)} (h : BundledRewrite K fa ta ba es fs) :
    Zeta.EdgeRewrite K (es.map TaggedEdge.edge) (fs.map TaggedEdge.edge) := by
  induction h with
  | legacy h => exact h.erase
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | twinBundle pre post a b v w _ =>
    simpa only [List.map_append, List.map_cons, TaggedEdge.edge] using
      (Zeta.EdgeRewrite.twin (K := K) (pre.map TaggedEdge.edge)
        (post.map TaggedEdge.edge) v w)

/-- Actual raw mate reverses both raw occurrence and index. -/
def RawProjectionData.tokenMate {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    {P : RetainedProvenance B G O} {c : Placement} (A : RawProjectionData P c)
    (a : RawToken B c) : RawToken B c :=
  (B.twin c a.1, (A.path a.1).length - 1 - a.2)

/-- Authorize a whole opposing bundle without requiring its ordinary
internal direction to lie in K. Each tag is a distinct valid occurrence,
and the reverse order is the actual raw matching, not coordinate search. -/
def RawProjectionData.BundleAllowed {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    {P : RetainedProvenance B G O} {c : Placement} (A : RawProjectionData P c)
    (a b : List (RawToken B c)) (v w : Zeta.Point) : Prop :=
  a ≠ [] ∧ a.Nodup ∧ b.Nodup ∧ List.Disjoint a b ∧
    A.IsTaggedPath a v w ∧ A.IsTaggedPath b w v ∧
    b = a.reverse.map A.tokenMate ∧
    (∀ t ∈ a, t.2 < (A.path t.1).length ∧ B.twin c t.1 ≠ t.1) ∧
    (∀ t ∈ b, t.2 < (A.path t.1).length ∧ B.twin c t.1 ≠ t.1)

/-- The same finite diagram provides both raw rewrites. There is no Events
premise. Source and target erasures are the actual motion transports of
the positively oriented original retained occurrences. -/
structure ProjectionProvenance {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : RetainedProvenance B G O) (K : Subfield ℝ)
    (h : Zeta.DirectionControl K G) where
  source : RawProjectionData P .source
  target : RawProjectionData P .target
  sourceOuter : List (TaggedEdge (RawToken B .source))
  targetOuter : List (TaggedEdge (RawToken B .target))
  sourceErasure : source.tagged.map TaggedEdge.edge =
    Zeta.joinCycles (Zeta.retainedCycle G (P.forward .source))
  targetErasure : target.tagged.map TaggedEdge.edge =
    Zeta.joinCycles (fun i => (Zeta.directionAffine K G h i).transport
      (Zeta.retainedCycle G (P.forward .source) i))
  sourceOuterErasure : sourceOuter.map TaggedEdge.edge = Zeta.triangleEdges UnitSquareSide
  targetOuterErasure : targetOuter.map TaggedEdge.edge = Zeta.squareEdges
  sourceRewrite : BundledRewrite K source.FlatAllowed source.TwinAllowed source.BundleAllowed
    source.tagged sourceOuter
  targetRewrite : BundledRewrite K target.FlatAllowed target.TwinAllowed target.BundleAllowed
    target.tagged targetOuter

/-- Construct Zeta's actual projection certificate from the event-independent
direction condition and the very same tagged raw incidence. -/
def ProjectionProvenance.toActual {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    {P : RetainedProvenance B G O} {K : Subfield ℝ} {h : Zeta.DirectionControl K G}
    (A : ProjectionProvenance P K h) : Zeta.ActualProjection K G where
  forward := P.forward .source
  affine := Zeta.directionAffine K G h
  actualMotion := by
    intro i v
    exact Zeta.affineOfMotion_actual K (D.motion i) _ v
  detSign := fun i => Zeta.affineOfMotion_detSign K (D.motion i) _
  closed := Zeta.retainedCycle_closed G (P.forward .source)
  rawSource := by
    simpa only [A.sourceErasure, A.sourceOuterErasure] using A.sourceRewrite.erase
  rawTarget := by
    simpa only [A.targetErasure, A.targetOuterErasure] using A.targetRewrite.erase

theorem projection_contradiction_certified {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    {P : RetainedProvenance B G O} {K : Subfield ℝ} {h : Zeta.DirectionControl K G}
    (hK : Zeta.FieldObstruction K) (A : ProjectionProvenance P K h) : False :=
  Zeta.projection_contradiction_diagram K G hK A.toActual

end CurvedDudeney
