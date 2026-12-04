import CurvedDudeney.RawFinite

set_option autoImplicit false
namespace CurvedDudeney.Delta

/-- All words of a prescribed length over a finite list. -/
def tuples {α : Type} (alphabet : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap fun a => (tuples alphabet n).map (fun xs => a :: xs)

theorem tuples_complete {α : Type} (alphabet xs : List α)
    (h : ∀ x ∈ xs, x ∈ alphabet) : xs ∈ tuples alphabet xs.length := by
  induction xs with
  | nil => simp [tuples]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, tuples, List.mem_flatMap, List.mem_map]
    exact ⟨a, ha, xs, ht, rfl⟩

def boundedTuples {α : Type} (alphabet : List α) (bound : ℕ) : List (List α) :=
  (List.range (bound + 1)).flatMap (tuples alphabet)

theorem boundedTuples_complete {α : Type} (alphabet xs : List α) (bound : ℕ)
    (hlen : xs.length ≤ bound) (h : ∀ x ∈ xs, x ∈ alphabet) :
    xs ∈ boundedTuples alphabet bound := by
  apply List.mem_flatMap.mpr
  exact ⟨xs.length, List.mem_range.mpr (by omega), tuples_complete alphabet xs h⟩

def sideCost (s : SideWord) : ℕ := s.tipPorts + s.openSidePorts.sum

def sideOptions (triangle : Bool) : List SideWord :=
  (if triangle then [0] else [0, 1, 2]).flatMap fun c =>
    ((boundedTuples [1, 2] 4).filter fun xs =>
      c + xs.sum ≤ 4 && (!triangle || !xs.isEmpty)).map fun xs =>
        ⟨c, xs⟩

/-- Unreduced exterior words, retaining all rotations/reflections. -/
def wordOptions (triangle : Bool) : List (List SideWord) :=
  (tuples (sideOptions triangle) (if triangle then 3 else 4)).filter fun w =>
    let budget := (w.map sideCost).sum
    let junctions := (w.map fun s =>
      (if s.tipPorts = 0 then 0 else 1) + s.openSidePorts.length).sum
    2 ≤ budget && budget ≤ 4 && 2 ≤ junctions &&
      w.any (fun s => !s.openSidePorts.isEmpty)

theorem sideOptions_complete (triangle : Bool) (s : SideWord)
    (hc : s.tipPorts ∈ (if triangle then [0] else [0, 1, 2]))
    (hlen : s.openSidePorts.length ≤ 4)
    (hp : ∀ x ∈ s.openSidePorts, x ∈ ([1, 2] : List ℕ))
    (hbudget : s.tipPorts + s.openSidePorts.sum ≤ 4)
    (hne : triangle = true → s.openSidePorts ≠ []) :
    s ∈ sideOptions triangle := by
  rcases s with ⟨c, xs⟩
  apply List.mem_flatMap.mpr
  refine ⟨c, hc, List.mem_map.mpr ?_⟩
  refine ⟨xs, List.mem_filter.mpr ⟨boundedTuples_complete _ _ _ hlen hp, ?_⟩, rfl⟩
  cases triangle with
  | false => simp [hbudget]
  | true =>
    cases xs with
    | nil => exact False.elim (hne rfl rfl)
    | cons a xs =>
      simp
      exact hbudget

theorem wordOptions_complete (triangle : Bool) (w : List SideWord)
    (hlen : w.length = (if triangle then 3 else 4))
    (hs : ∀ s ∈ w, s ∈ sideOptions triangle)
    (hfilter : (let budget := (w.map sideCost).sum
      let junctions := (w.map fun s =>
        (if s.tipPorts = 0 then 0 else 1) + s.openSidePorts.length).sum
      2 ≤ budget && budget ≤ 4 && 2 ≤ junctions &&
        w.any (fun s => !s.openSidePorts.isEmpty)) = true) :
    w ∈ wordOptions triangle := by
  apply List.mem_filter.mpr
  refine ⟨?_, hfilter⟩
  rw [← hlen]
  exact tuples_complete (sideOptions triangle) w hs

/-- One exterior site, with the side row of the outgoing boundary interval. -/
structure ExteriorSite where
  ports : ℕ
  wedge : ℕ
  row : ℕ
  deriving DecidableEq, Repr

def exteriorSites (triangle : Bool) (w : List SideWord) : List ExteriorSite :=
  (w.zipIdx).flatMap fun (s, i) =>
    let row := if triangle then i else i + 3
    ⟨s.tipPorts, if triangle then 2 else 3, row⟩ ::
      s.openSidePorts.map (fun p => ⟨p, 6, row⟩)

/-- Owner of the outgoing exterior interval. Consecutive owners agree at
nonjunctions and differ at junctions. Enumerating interval owners rather
than maximal exterior runs is equivalent when this test is imposed. -/
def ownerTest (triangle : Bool) (sites : List ExteriorSite) (owners : List ℕ) : Bool :=
  let n := sites.length
  let prev := fun i : ℕ => (i + n - 1) % n
  let tips := ((List.range n).filter fun i => (sites[i]?.map ExteriorSite.wedge) != some 6)
  let atTip := fun i : ℕ =>
    match sites[i]? with
    | none => []
    | some s =>
      if s.ports = 2 then [0, 1, 2]
      else if s.ports = 1 then [owners[i]!, owners[prev i]!]
      else [owners[i]!]
  let disjoint := fun a b : List ℕ => a.all (fun x => !b.contains x)
  (List.range n).all (fun i =>
    match sites[i]? with
    | none => false
    | some s => if s.ports = 0 then owners[i]! == owners[prev i]!
      else owners[i]! != owners[prev i]!) &&
    (if triangle then
      match tips with
      | [a, b, c] => disjoint (atTip a) (atTip b) &&
          disjoint (atTip a) (atTip c) && disjoint (atTip b) (atTip c)
      | _ => false
    else match tips with
      | [a, b, c, d] => disjoint (atTip a) (atTip c) && disjoint (atTip b) (atTip d)
      | _ => false)

structure Profile where
  sites : List ExteriorSite
  triples : ℕ
  deriving DecidableEq, Repr

def profiles (triangle : Bool) : List Profile :=
  (wordOptions triangle).filterMap fun w =>
    let sites := exteriorSites triangle w
    if (tuples [0, 1, 2] sites.length).any (ownerTest triangle sites) then
      some ⟨sites, 4 - (sites.map ExteriorSite.ports).sum⟩
    else none

/-- A concrete accepted owner labeling witnesses the profile's inclusion. -/
theorem profiles_complete (triangle : Bool) (w : List SideWord) (owners : List ℕ)
    (hw : w ∈ wordOptions triangle)
    (hlen : owners.length = (exteriorSites triangle w).length)
    (howners : ∀ i ∈ owners, i ∈ ([0, 1, 2] : List ℕ))
    (htest : ownerTest triangle (exteriorSites triangle w) owners = true) :
    (⟨exteriorSites triangle w,
      4 - ((exteriorSites triangle w).map ExteriorSite.ports).sum⟩ : Profile)
        ∈ profiles triangle := by
  have hm : owners ∈ tuples [0, 1, 2] (exteriorSites triangle w).length := by
    rw [← hlen]
    exact tuples_complete _ _ howners
  have ha : (tuples [0, 1, 2] (exteriorSites triangle w).length).any
      (ownerTest triangle (exteriorSites triangle w)) = true :=
    List.any_eq_true.mpr ⟨owners, hm, htest⟩
  unfold profiles
  apply List.mem_filterMap.mpr
  exact ⟨w, hw, by simp [ha]⟩

/-- Internal state carries placement labels separately from model data. -/
structure PartialModel where
  degrees : List ℕ
  charges : List ℤ
  placements : List Bool
  leaves : List Leaf

def baseProfile (triangle : Bool) (p : Profile) (f : ℕ) : PartialModel :=
  let n := p.sites.length
  let sign : ℤ := if triangle then 1 else -1
  let degrees := p.sites.map (fun s => s.ports + 1) ++
    (List.range p.triples).map (fun i => if i < f then 2 else 3)
  { degrees := degrees
    charges := p.sites.map (fun s => sign * ((s.wedge : ℤ) - 6 * ((s.ports : ℤ) + 1))) ++
      List.replicate p.triples (-6 * sign)
    placements := List.replicate degrees.length triangle
    leaves := (p.sites.zipIdx).map fun (s, i) =>
      ⟨i, (i+1) % n, s.row, true, if triangle then 0 else 1⟩ }

def joinProfiles (t s : PartialModel) : PartialModel :=
  let off := t.degrees.length
  { degrees := t.degrees ++ s.degrees
    charges := t.charges ++ s.charges
    placements := t.placements ++ s.placements
    leaves := t.leaves ++ s.leaves.map (fun e =>
      { e with start := off + e.start, finish := off + e.finish }) }

def addOrdinary (p : PartialModel) (triangle : Bool) : PartialModel :=
  { p with
    degrees := p.degrees ++ [2]
    charges := p.charges ++ [0]
    placements := p.placements ++ [triangle] }

/-- The fresh name is exactly the next unused ID. All old suitable names,
including ones introduced by earlier runs, are retained. -/
def endpointOptions (p : PartialModel) (triangle : Bool) (passes : List ℕ) :
    List (ℕ × PartialModel) :=
  ((List.range p.degrees.length).filter fun i =>
    p.placements[i]! == triangle && 2 ≤ p.degrees[i]! && !passes.contains i).map
      (fun i => (i, p)) ++ [(p.degrees.length, addOrdinary p triangle)]

theorem endpointOptions_existing (p : PartialModel) (triangle : Bool)
    (passes : List ℕ) (i : ℕ) (hi : i < p.degrees.length)
    (h : (p.placements[i]! == triangle && 2 ≤ p.degrees[i]! &&
      !passes.contains i) = true) :
    (i, p) ∈ endpointOptions p triangle passes := by
  unfold endpointOptions
  apply List.mem_append.mpr
  exact Or.inl (List.mem_map.mpr ⟨i, List.mem_filter.mpr
    ⟨List.mem_range.mpr hi, h⟩, rfl⟩)

theorem endpointOptions_fresh (p : PartialModel) (triangle : Bool) (passes : List ℕ) :
    (p.degrees.length, addOrdinary p triangle) ∈ endpointOptions p triangle passes := by
  unfold endpointOptions
  apply List.mem_append.mpr
  exact Or.inr (by simp)

def runLeaves (row : ℕ) (positive : Bool) (xs : List ℕ) : List Leaf :=
  (xs.zip xs.tail).map fun (a, b) => ⟨a, b, row, positive, row - 5⟩

def runPatterns : List ℕ → List (List ℕ × List ℕ)
  | [x] => [([x], [])]
  | [x, y] => [([x,y], []), ([y,x], []), ([x], [y]), ([y], [x])]
  | _ => []

/-- One or two pass run. Both orders and both stopping-side patterns for
two passes are included, with the first pass normalized to the plus side. -/
def extendRun (p : PartialModel) (row : ℕ) (passes : List ℕ) : List PartialModel :=
  let triangle := p.placements[passes.head!]!
  (endpointOptions p triangle passes).flatMap fun (a, p₁) =>
    ((endpointOptions p₁ triangle passes).filter fun q => a < q.1).flatMap fun (b, p₂) =>
      (runPatterns passes).map fun (plus, minus) =>
        { p₂ with leaves := p₂.leaves ++
            runLeaves row true (a :: plus ++ [b]) ++
            runLeaves row false (b :: minus.reverse ++ [a]) }

theorem extendRun_complete (p p₁ p₂ : PartialModel) (row : ℕ)
    (passes plus minus : List ℕ) (a b : ℕ)
    (ha : (a, p₁) ∈ endpointOptions p p.placements[passes.head!]! passes)
    (hb : (b, p₂) ∈ endpointOptions p₁ p.placements[passes.head!]! passes)
    (hab : a < b) (hp : (plus, minus) ∈ runPatterns passes) :
    { p₂ with leaves := p₂.leaves ++
        runLeaves row true (a :: plus ++ [b]) ++
        runLeaves row false (b :: minus.reverse ++ [a]) } ∈ extendRun p row passes := by
  unfold extendRun
  apply List.mem_flatMap.mpr
  refine ⟨(a, p₁), ha, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(b, p₂), List.mem_filter.mpr ⟨hb, by simp [hab]⟩, ?_⟩
  exact List.mem_map.mpr ⟨(plus, minus), hp, rfl⟩

def extendRuns (row : ℕ) (p : PartialModel) : List (List ℕ) → List PartialModel
  | [] => [p]
  | r :: rs => (extendRun p row r).flatMap fun q => extendRuns (row + 1) q rs

def sameChord (e f : Leaf) : Bool :=
  (e.start == f.start && e.finish == f.finish) ||
  (e.start == f.finish && e.finish == f.start)

def distinctChords : List Leaf → Bool
  | [] => true
  | e :: es => !(es.any (sameChord e)) && distinctChords es

def flagsAt (p : PartialModel) (i : ℕ) : ℕ :=
  (p.leaves.filter (fun e => e.start == i)).length +
    (p.leaves.filter (fun e => e.finish == i)).length

def finalFilter (p : PartialModel) : Bool :=
  p.leaves.length % 2 == 0 && distinctChords p.leaves &&
    (List.range p.degrees.length).all fun i =>
      flagsAt p i % 2 == 0 && flagsAt p i ≤ 2 * p.degrees[i]!

def passFilter (t s : Profile) (ft fs : ℕ) : Bool :=
  let f := ft + fs
  let score := fun (p : Profile) (k r : ℕ) =>
    (p.sites.length : ℤ) + 2 * (p.triples : ℤ) - (k : ℤ) - 2 * (r : ℤ)
  (f ≠ 0 || (t.sites.length + s.sites.length) % 2 == 0) &&
    (f == 0 || (List.range (t.triples - ft + 1)).any fun rt =>
      (List.range (s.triples - fs + 1)).any fun rs => score t ft rt == score s fs rs) &&
    (!(f == 2 && t.triples + s.triples == 2) ||
      (t.sites ++ s.sites).any (fun x => x.ports == 2))

def modelsFor (t s : Profile) : List Model :=
  (List.range (min t.triples 2 + 1)).flatMap fun ft =>
    ((List.range (min s.triples (2-ft) + 1)).filter (passFilter t s ft)).flatMap fun fs =>
      let pt := baseProfile true t ft
      let ps := baseProfile false s fs
      let p := joinProfiles pt ps
      let tp := (List.range ft).map (fun i => t.sites.length + i)
      let sp := (List.range fs).map (fun i => pt.degrees.length + s.sites.length + i)
      let passes := tp ++ sp
      let runs := [passes.map (fun x => [x])] ++
        (if ft == 2 || fs == 2 then [[passes]] else [])
      runs.flatMap fun rs =>
        ((extendRuns 7 p rs).filter finalFilter).map fun q =>
          ⟨q.degrees, q.charges, q.leaves, 7 + rs.length, 2 + rs.length⟩

/-- Executable draft of R3's finite generator, without the optional exterior
dihedral reduction or final numerical deduplication. Its geometric coverage
and equivalence to the reference enumeration remain proof obligations. -/
def generatedModels : List Model :=
  (profiles true).flatMap fun t => (profiles false).flatMap (modelsFor t)

/-- Membership through the same run extension choices, not a new model. -/
theorem extendRuns_step (row : ℕ) (p q : PartialModel) (r : List ℕ)
    (rs : List (List ℕ)) (m : PartialModel)
    (hq : q ∈ extendRun p row r) (hm : m ∈ extendRuns (row+1) q rs) :
    m ∈ extendRuns row p (r :: rs) := by
  exact List.mem_flatMap.mpr ⟨q, hq, hm⟩

end CurvedDudeney.Delta
