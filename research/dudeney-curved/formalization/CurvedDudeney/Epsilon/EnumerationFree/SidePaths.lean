import CurvedDudeney.Epsilon.EnumerationFree.CoordinateRows
import CurvedDudeney.Epsilon.EnumerationFree.Surjectivity

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Epsilon
open EnumerationFree
open scoped BigOperators Matrix Classical

/-- The actual sequence of successor edges, retaining every occurrence. -/
inductive SuccessorChain {X : Type} (next : X → X) : X → X → List X → Prop
  | nil (p : X) : SuccessorChain next p p []
  | cons (p q : X) (is : List X) :
      SuccessorChain next (next p) q is → SuccessorChain next p q (p::is)

def chainEdges {X : Type} (next : X → X) (point : X → Coord)
    (is : List X) : List CoordEdge :=
  is.map fun i => (point i,point (next i))

theorem chainEdges_chain {X : Type} {next : X → X} {p q : X}
    {is : List X} (C : SuccessorChain next p q is) (point : X → Coord) :
    EndpointChain (point p) (point q) (chainEdges next point is) := by
  induction C with
  | nil p => exact EndpointChain.nil (point p)
  | cons p q is C ih =>
    exact EndpointChain.cons _ _ _ _ ih

def coordStep (p v : Coord) (t : ℝ) : Coord :=
  (p.1+t*v.1,p.2+t*v.2)

theorem coordStep_add (p v : Coord) (s t : ℝ) :
    coordStep (coordStep p v s) v t=coordStep p v (s+t) := by
  apply Prod.ext <;> simp only [coordStep]
  all_goals ring

theorem chain_displacement {X : Type} {next : X → X} {p q : X}
    {is : List X} (C : SuccessorChain next p q is)
    (point : X → Coord) (w : X → ℝ) (v : Coord)
    (h : ∀ i ∈ is, point (next i)=coordStep (point i) v (w i)) :
    point q=coordStep (point p) v ((is.map w).sum) := by
  induction C with
  | nil p => simp [coordStep]
  | cons p q is C ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih (fun i hi => h i (by simp [hi])),h p (by simp),coordStep_add]

theorem coordStep_onLine (p v q : Coord) (t : ℝ)
    (h : onCoordLine p v q) : onCoordLine p v (coordStep q v t) := by
  obtain ⟨s,rfl⟩ := h
  exact ⟨s+t,coordStep_add p v s t⟩

theorem chain_onLine {X : Type} {next : X → X} {p q : X}
    {is : List X} (C : SuccessorChain next p q is)
    (point : X → Coord) (w : X → ℝ) (base v : Coord)
    (hbase : onCoordLine base v (point p))
    (h : ∀ i ∈ is, point (next i)=coordStep (point i) v (w i)) :
    ∀ e ∈ chainEdges next point is,
      onCoordLine base v e.1 ∧ onCoordLine base v e.2 := by
  induction C with
  | nil p => simp [chainEdges]
  | cons p q is C ih =>
    have hn : onCoordLine base v (point (next p)) := by
      rw [h p (by simp)]
      exact coordStep_onLine base v (point p) (w p) hbase
    intro e he
    simp only [chainEdges,List.map_cons,List.mem_cons] at he
    rcases he with rfl|he
    · exact ⟨hbase,hn⟩
    · exact ih hn (fun i hi => h i (by simp [hi])) e he

theorem endpointChain_append {p q r : Coord} {es fs : List CoordEdge}
    (A : EndpointChain p q es) (B : EndpointChain q r fs) :
    EndpointChain p r (es++fs) := by
  induction A with
  | nil p => exact B
  | cons p q s es A ih => exact EndpointChain.cons _ _ _ _ (ih B)

theorem endpointChain_reverse {p q : Coord} {es : List CoordEdge}
    (A : EndpointChain p q es) :
    EndpointChain q p (es.reverse.map fun e => (e.2,e.1)) := by
  induction A with
  | nil p => exact EndpointChain.nil p
  | cons p q r es A ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    exact endpointChain_append ih (EndpointChain.cons q p p [] (EndpointChain.nil p))

def join3List {X : Type} (L : Fin 3 → List X) : List X :=
  L 0++L 1++L 2
def join4List {X : Type} (L : Fin 4 → List X) : List X :=
  L 0++L 1++L 2++L 3

def sourceRow (i : Fin 3) : Fin 7 := ⟨i.val,by omega⟩
def targetRow (i : Fin 4) : Fin 7 := ⟨i.val+3,by omega⟩

section ExteriorPaths
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W} (E : ExteriorData S)

/-- Exact side walks on the actual successor permutation. In particular the
last interval of each side ends at the next tip, not merely at some tip.
The target uses its global clockwise order (3,6,5,4). -/
structure ExteriorSidePaths where
  head : Fin 7 → Fin (2*E.m)
  headExact : ∀ r, (E.sideOrder r).head?=some (head r)
  source : ∀ i : Fin 3, SuccessorChain E.next
    (head (sourceRow i)) (head (sourceRow (i+1))) (E.sideOrder (sourceRow i))
  target : ∀ i : Fin 4, SuccessorChain E.next
    (head (targetRow i)) (head (targetRow (i-1))) (E.sideOrder (targetRow i))

variable {E} (P : ExteriorSidePaths E)

theorem side_member (r : Fin 7) (i : Fin (2*E.m)) (hi : i∈E.sideOrder r) :
    E.side i=r := (E.sideExact r i).1 hi

/-- The determinant decoder uses the real side lists. Reversing a target
list changes its orientation but not the collapsed tip coordinates. -/
def collapsedSidesOfPaths (point : Fin (2*E.m) → Coord)
    (w : Fin (2*E.m) → ℝ) (dir : Fin 7 → Coord) (reverseTarget : Bool)
    (hstep : ∀ i, point (E.next i)=coordStep (point i) (dir (E.side i)) (w i))
    (hT : ∀ i : Fin 3, point (P.head (sourceRow i))=triangleVertex i)
    (hS : ∀ i : Fin 4, point (P.head (targetRow i))=(0,0)) : CollapsedSides where
  T := fun i => chainEdges E.next point (E.sideOrder (sourceRow i))
  S := fun i => if reverseTarget then
    (chainEdges E.next point (E.sideOrder (targetRow i))).reverse.map
      (fun e => (e.2,e.1))
    else chainEdges E.next point (E.sideOrder (targetRow i))
  Tdir := fun i => dir (sourceRow i)
  Sdir := fun i => dir (targetRow i)
  Tchain := by
    intro i
    simpa only [hT] using chainEdges_chain (P.source i) point
  Schain := by
    intro i
    cases reverseTarget
    · simpa only [Bool.false_eq_true,if_false,hS] using
        chainEdges_chain (P.target i) point
    · simpa only [if_true,hS] using
        endpointChain_reverse (chainEdges_chain (P.target i) point)
  Tline := by
    intro i e he
    have hp : onCoordLine (triangleVertex i) (dir (sourceRow i))
        (point (P.head (sourceRow i))) := by
      rw [hT]
      exact ⟨0,by simp⟩
    exact chain_onLine (P.source i) point w _ _ hp
      (fun k hk => by rw [hstep,(E.sideExact _ _).1 hk]) e he
  Sline := by
    intro i e he
    have hp : onCoordLine (0,0) (dir (targetRow i))
        (point (P.head (targetRow i))) := by
      rw [hS]
      exact ⟨0,by simp⟩
    have hl := chain_onLine (P.target i) point w _ _ hp
      (fun k hk => by rw [hstep,(E.sideExact _ _).1 hk])
    cases reverseTarget
    · exact hl e he
    · change e ∈ (chainEdges E.next point (E.sideOrder (targetRow i))).reverse.map
        (fun e => (e.2,e.1)) at he
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      have h := hl f (List.mem_reverse.mp hf)
      exact ⟨h.2,h.1⟩

end ExteriorPaths
end CurvedDudeney.Epsilon
