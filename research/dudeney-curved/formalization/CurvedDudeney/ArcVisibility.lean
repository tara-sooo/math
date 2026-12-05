import CurvedDudeney.ArcProjection
import CurvedDudeney.Delta.RoundTwoCover

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta

local instance : Fintype Placement where
  elems := {.source, .target}
  complete := by intro c; cases c <;> simp

/-- The existing C/I involutions on actual flags; each flag refers to a
real corner ID (start = preceding corner). -/
abbrev ArcSlot {D : Three} (G : RetainedDiagram D) := Occurrence G × Bool

def arcSlotSite {D : Three} {G : RetainedDiagram D} (s : ArcSlot G) : DiagramSite G :=
  ⟨s.1.1,G.site s.1.1 s.1.2 s.2⟩

def LeafFreeArcOrbit {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (e : Occurrence G) : Prop :=
  ∀ n : ℕ, O.twin (alternatingWalk congruent O.twin e n) ≠
    alternatingWalk congruent O.twin e n

/-- A genuine closed slot itinerary, with at least one C and no fixed I.
It is not a claim that the corresponding plane isometry is the identity. -/
def ClosedArcSlot {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (s : ArcSlot G) : Prop :=
  LeafFreeArcOrbit O s.1 ∧ ∃ n : ℕ, 0 < n ∧
    alternatingWalk slotC (slotI O) s (2*n) = s

theorem leafFreeArcOrbit_closedSlot {D : Three} {G : RetainedDiagram D}
    (O : Overlap G) (s : ArcSlot G) (h : LeafFreeArcOrbit O s.1) :
    ClosedArcSlot O s := by
  obtain ⟨n,hn,he⟩ := iterateMap_periodic (slotI O ∘ slotC)
    ((slotI_involutive O).injective.comp slotC_involutive.injective) s
  refine ⟨h,n,hn,?_⟩
  have hmod : (2*n)%2 = 0 := by omega
  have hdiv : (2*n)/2 = n := by omega
  rw [alternatingWalk,if_pos hmod,hdiv]
  exact he

theorem arc_congruent_slot_component {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : ArcDiagramProvenance B G O) (e : Fin G.edgeCount) (b : Bool) :
    sameComponent G ⟨.source,G.site .source e b⟩ ⟨.target,G.site .target e b⟩ := by
  cases b with
  | true => exact .single ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  | false =>
    have hs := P.siteCorner .source (G.next.symm e)
    have ht := P.siteCorner .target (G.next.symm e)
    rw [Equiv.apply_symm_apply] at hs ht
    rw [← hs,← ht]
    exact .single ⟨G.next.symm e,Or.inl ⟨rfl,rfl⟩⟩

theorem arc_slotC_component {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : ArcDiagramProvenance B G O) (s : ArcSlot G) :
    sameComponent G (arcSlotSite s) (arcSlotSite (slotC s)) := by
  rcases s with ⟨⟨c,e⟩,b⟩
  cases c
  · exact arc_congruent_slot_component P e b
  · exact sameComponent_symm (arc_congruent_slot_component P e b)

theorem arc_slotI_site {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : ArcDiagramProvenance B G O) (s : ArcSlot G) :
    arcSlotSite (slotI O s) = arcSlotSite s := by
  rcases s with ⟨⟨c,e⟩,b⟩
  by_cases he : O.twin (c,e) = (c,e)
  · have hslot : slotI O ((c,e),b) = ((c,e),b) := by
      apply Prod.ext
      · exact he
      · change (if O.flip (c,e) then !b else b) = b
        simp [O.fixedBit _ he]
    exact congrArg arcSlotSite hslot
  · let f := (O.twin (c,e)).2
    have ht : O.twin (c,e) = (c,f) := Prod.ext (O.samePlacement (c,e)) rfl
    have hx := O.coords (c,e) b he
    rw [ht] at hx
    have hs := (P.actualSiteEq c e f b _).2 hx
    let b' := if O.flip (c,e) then !b else b
    have hslot : slotI O ((c,e),b) = ((c,f),b') :=
      congrArg (fun z : Occurrence G => (z,b')) ht
    calc
      arcSlotSite (slotI O ((c,e),b)) = arcSlotSite ((c,f),b') :=
        congrArg arcSlotSite hslot
      _ = arcSlotSite ((c,e),b) :=
        congrArg (fun t => (⟨c,t⟩ : DiagramSite G)) hs.symm

theorem arc_walk_component {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : ArcDiagramProvenance B G O) (s : ArcSlot G) (n : ℕ) :
    sameComponent G (arcSlotSite s)
      (arcSlotSite (alternatingWalk slotC (slotI O) s n)) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [alternatingWalk_step]
    split
    · exact sameComponent_trans ih (arc_slotC_component P _)
    · rw [arc_slotI_site P]
      exact ih

theorem arcComponentRank_eq {D : Three} {G : RetainedDiagram D} {x y : DiagramSite G}
    (h : sameComponent G x y) : arcComponentRank G x = arcComponentRank G y := by
  classical
  have hc (z : DiagramSite G) : sameComponent G x z ↔ sameComponent G y z :=
    ⟨fun hz => sameComponent_trans (sameComponent_symm h) hz,
     fun hz => sameComponent_trans h hz⟩
  have he (z : DiagramSite G) :
      Relation.ReflTransGen (cornerLink G) x z ↔
      Relation.ReflTransGen (cornerLink G) y z := hc z
  simp only [arcComponentRank,he]

/-- Residual (W) arcs are closed under congruence and actual whole
overlap. Straight W arcs are included, without treating them as leaves. -/
theorem residualArc_leafFree {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : ArcDiagramProvenance B G O) (e : Occurrence G)
    (h : B.selected (P.arcID e.2) = false) : LeafFreeArcOrbit O e := by
  have hs (n : ℕ) : B.selected (P.arcID
      (alternatingWalk congruent O.twin e n).2) = false := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [alternatingWalk_step]
      split
      · exact ih
      · exact (P.residualTwin _ _ ih).2
  intro n
  exact (P.residualTwin _ _ (hs n)).1

/-- Actual touched sites and trace relation, prior to model naming.
Each link is induced by a real leaf-to-leaf path with its own bit. -/
def arcTouched {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (x : DiagramSite G) : Prop :=
  ∃ (e : Occurrence G) (b : Bool), O.twin e = e ∧ arcSlotSite (e,b) = x

def arcTraceLink {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (x y : DiagramSite G) : Prop :=
  ∃ (path : EdgePath O) (b : Bool),
    arcSlotSite (path.edge 0,b) = x ∧
    arcSlotSite (path.edge path.length,path.bit path.length b) = y

/-- The mod-two trace bound uses the actual full multigraph. Delta must
construct the palette from trace classes (not from model Admissible).
This target expresses the exact finite cardinal bound as a palette. -/
def ArcTraceBound {D : Three} {G : RetainedDiagram D} (O : Overlap G) : Prop :=
  ∀ x : DiagramSite G, ∃ palette : DiagramSite G → ℕ,
    (∀ y, sameComponent G x y → arcTouched O y →
      palette y < arcComponentRank G x + 1) ∧
    ∀ y z, sameComponent G x y → sameComponent G x z →
      arcTouched O y → arcTouched O z →
      (palette y = palette z ↔ Relation.ReflTransGen (arcTraceLink O) y z)

/-- R5 graph proof targets, on actual arcs BEFORE model generation.
The first field is the forest exclusion for a closed nonbacktracking
slot walk; the second is the tree same-site leaf restriction for trace.
The direction field is required only after EVERY residual arc is gone. -/
structure ArcTreeSupply {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : ArcDiagramProvenance B G O) : Prop where
  periodicNotTree : ∀ s, ClosedArcSlot O s →
    0 < arcComponentRank G (arcSlotSite s)
  treeLeafDistinct : ∀ (path : EdgePath O) (b : Bool),
    arcComponentRank G (arcSlotSite (path.edge 0,b)) = 0 →
    arcSlotSite (path.edge 0,b) ≠ arcSlotSite (path.edge path.length,path.bit path.length b)
  sourceReach : ∀ e, ∃ j,
    O.twin (.source,j) = (.source,j) ∧
    Beta.arcPhysical .source (B.arc (P.arcID j)) ⊆ frontier triangle ∧
    Relation.ReflTransGen (fun a b => G.next a = b) j e
  allStraightDirections : (∀ e, B.selected (P.arcID e) = true) →
    (∀ c e b, arcComponentRank G ⟨c,G.site c e b⟩ = 0) →
    Zeta.DirectionControl Zeta.realCyclotomic G

/-- Under the hypothesis that every leaf flag lies in a tree, both slots
of an arc belong to trees or neither does. This is conditional on the
all-leaf-tree hypothesis; the unconditional R3 version is not assumed. -/
theorem arc_zeroAlongEdge_of_leafTrees {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    {P : ArcDiagramProvenance B G O} (V : ArcTreeSupply P)
    (hleaf : ∀ (e : Occurrence G), O.twin e = e → ∀ b,
      arcComponentRank G (arcSlotSite (e,b)) = 0)
    (e : Occurrence G) :
    arcComponentRank G (arcSlotSite (e,false)) = 0 ↔
    arcComponentRank G (arcSlotSite (e,true)) = 0 := by
  classical
  by_cases hex : LeafFreeArcOrbit O e
  · have hn (b : Bool) := V.periodicNotTree (e,b)
        (leafFreeArcOrbit_closedSlot O (e,b) hex)
    have h0 := hn false
    have h1 := hn true
    constructor <;> intro h <;> omega
  · have hreach : ∃ n, O.twin (alternatingWalk congruent O.twin e n) =
      alternatingWalk congruent O.twin e n := by
      by_contra h
      exact hex (fun n hn => h ⟨n,hn⟩)
    obtain ⟨n,hn⟩ := hreach
    have hz (b : Bool) : arcComponentRank G (arcSlotSite (e,b)) = 0 := by
      have hr := arcComponentRank_eq (arc_walk_component P (e,b) n)
      rw [slotWalk_eq] at hr
      exact hr.trans (hleaf _ hn _)
    exact ⟨fun _ => hz true,fun _ => hz false⟩

/-- All-tree corner components force W to be empty before any angle-grid
argument. Thus no false first-exit/chord direction compatibility premise. -/
theorem allSelected_of_allTreeArcs {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    {P : ArcDiagramProvenance B G O} (V : ArcTreeSupply P)
    (h : ∀ c e b, arcComponentRank G ⟨c,G.site c e b⟩ = 0) :
    ∀ e, B.selected (P.arcID e) = true := by
  intro e
  cases he : B.selected (P.arcID e)
  · have hc := leafFreeArcOrbit_closedSlot O ((.source,e),false)
        (residualArc_leafFree P (.source,e) he)
    have hn := V.periodicNotTree _ hc
    have hz : arcComponentRank G (arcSlotSite ((.source,e),false)) = 0 := h .source e false
    omega
  · rfl

theorem rank_visible_arcs {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    {P : ArcDiagramProvenance B G O} (A : RawAtomOrder P) (V : ArcTreeSupply P) :
    ∃ (e : Occurrence G) (b : Bool), O.twin e = e ∧
      0 < arcComponentRank G (arcSlotSite (e,b)) := by
  classical
  by_contra hn
  have hleaf : ∀ (e : Occurrence G), O.twin e = e → ∀ b,
      arcComponentRank G (arcSlotSite (e,b)) = 0 := by
    intro e he b
    by_contra h
    exact hn ⟨e,b,he,by omega⟩
  have hz (c : Placement) (e : Fin G.edgeCount) :
      arcComponentRank G ⟨c,G.site c e false⟩ = 0 ↔
      arcComponentRank G ⟨c,G.site c e true⟩ = 0 :=
    arc_zeroAlongEdge_of_leafTrees V hleaf (c,e)
  have hstep : ∀ i j, G.next i = j →
      arcComponentRank G ⟨.source,G.site .source i false⟩ = 0 →
      arcComponentRank G ⟨.source,G.site .source j false⟩ = 0 := by
    intro i j hij hi
    subst j
    rw [← P.siteCorner .source i]
    exact (hz .source i).mp hi
  have hs : ∀ e, arcComponentRank G ⟨.source,G.site .source e false⟩ = 0 := by
    intro e
    obtain ⟨j,hj,_,hje⟩ := V.sourceReach e
    have hj' : arcComponentRank G ⟨.source,G.site .source j false⟩ = 0 :=
      hleaf (.source,j) hj false
    induction hje with
    | refl => exact hj'
    | tail _ hbc ih => exact hstep _ _ hbc ih
  have hsource : ∀ e b, arcComponentRank G ⟨.source,G.site .source e b⟩ = 0 := by
    intro e b
    cases b
    · exact hs e
    · exact (hz .source e).mp (hs e)
  have hall : ∀ c e b, arcComponentRank G ⟨c,G.site c e b⟩ = 0 := by
    intro c e b
    cases c
    · exact hsource e b
    · rw [← arcComponentRank_eq (arc_congruent_slot_component P e b)]
      exact hsource e b
  exact Zeta.projection_contradiction_arcs A
    (V.allStraightDirections (allSelected_of_allTreeArcs V hall) hall)
    Zeta.realCyclotomic_obstruction

end CurvedDudeney.Delta
