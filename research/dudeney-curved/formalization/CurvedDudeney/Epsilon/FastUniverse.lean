import CurvedDudeney.ModelUniverse

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

/-- Same exterior words as Delta, with the monotone budget constraint
applied during generation rather than after forming the Cartesian product. -/
def budgetTuples (alphabet : List SideWord) : ℕ → ℕ → List (List SideWord)
  | 0, _ => [[]]
  | n+1, b => alphabet.flatMap (fun a =>
      if Delta.sideCost a ≤ b then
        (budgetTuples alphabet n (b-Delta.sideCost a)).map (fun xs => a::xs)
      else [])

theorem budgetTuples_complete (alphabet : List SideWord) (n b : ℕ)
    (w : List SideWord) (hw : w ∈ Delta.tuples alphabet n)
    (hb : (w.map Delta.sideCost).sum ≤ b) :
    w ∈ budgetTuples alphabet n b := by
  induction n generalizing b w with
  | zero => simpa [Delta.tuples,budgetTuples] using hw
  | succ n ih =>
    simp only [Delta.tuples,List.mem_flatMap,List.mem_map] at hw
    obtain ⟨a,ha,xs,hxs,rfl⟩ := hw
    simp only [List.map_cons,List.sum_cons] at hb
    have hcost : Delta.sideCost a ≤ b := by omega
    have hrest : (xs.map Delta.sideCost).sum ≤ b-Delta.sideCost a := by omega
    apply List.mem_flatMap.mpr
    refine ⟨a,ha,?_⟩
    simp only [if_pos hcost,List.mem_map]
    exact ⟨xs,ih _ _ hxs hrest,rfl⟩

def acceptWord (w : List SideWord) : Bool :=
  let budget := (w.map Delta.sideCost).sum
  let junctions := (w.map fun s =>
    (if s.tipPorts = 0 then 0 else 1) + s.openSidePorts.length).sum
  2 ≤ budget && budget ≤ 4 && 2 ≤ junctions &&
    w.any (fun s => !s.openSidePorts.isEmpty)

def acceptProfile (triangle : Bool) (w : List SideWord) : Option Delta.Profile :=
  let sites := Delta.exteriorSites triangle w
  if (Delta.tuples [0,1,2] sites.length).any (Delta.ownerTest triangle sites) then
    some ⟨sites,4-(sites.map Delta.ExteriorSite.ports).sum⟩
  else none

def fastProfiles (triangle : Bool) : List Delta.Profile :=
  ((budgetTuples (Delta.sideOptions triangle) (if triangle then 3 else 4) 4).filter
    acceptWord).filterMap (acceptProfile triangle)

theorem profiles_mem_fast (triangle : Bool) (p : Delta.Profile)
    (h : p ∈ Delta.profiles triangle) : p ∈ fastProfiles triangle := by
  obtain ⟨w,hw,hp⟩ := List.mem_filterMap.mp h
  have hh : w ∈ Delta.tuples (Delta.sideOptions triangle) (if triangle then 3 else 4) ∧
      acceptWord w = true := List.mem_filter.mp hw
  have hb : (w.map Delta.sideCost).sum ≤ 4 := by
    have h' := hh.2
    simp only [acceptWord,Bool.and_eq_true,decide_eq_true_eq] at h'
    tauto
  apply List.mem_filterMap.mpr
  exact ⟨w,List.mem_filter.mpr ⟨budgetTuples_complete _ _ _ _ hh.1 hb,hh.2⟩,hp⟩

def profilesStarting (triangle : Bool) (a : SideWord) : List Delta.Profile :=
  if Delta.sideCost a ≤ 4 then
    ((((budgetTuples (Delta.sideOptions triangle) (if triangle then 2 else 3)
      (4-Delta.sideCost a)).map (fun xs => a::xs)).filter acceptWord).filterMap
        (acceptProfile triangle))
  else []

theorem fastProfiles_split (triangle : Bool) :
    fastProfiles triangle = (Delta.sideOptions triangle).flatMap (profilesStarting triangle) := by
  unfold fastProfiles
  have h : budgetTuples (Delta.sideOptions triangle) (if triangle then 3 else 4) 4 =
      (Delta.sideOptions triangle).flatMap (fun a =>
        if Delta.sideCost a ≤ 4 then
          (budgetTuples (Delta.sideOptions triangle) (if triangle then 2 else 3)
            (4-Delta.sideCost a)).map (fun xs => a::xs)
        else []) := by cases triangle <;> rfl
  rw [h,List.filter_flatMap,List.filterMap_flatMap]
  apply congrArg (fun f : SideWord → List Delta.Profile => (Delta.sideOptions triangle).flatMap f)
  funext a
  by_cases ha : Delta.sideCost a ≤ 4 <;> simp [profilesStarting,ha]

/-- A proof of all models for the faster profile superset entails the
exact shared finite claim. It does not assume the external profile count. -/
theorem claim_of_fastProfiles (check : Model → Bool)
    (sound : ∀ (M : Model), check M = true →
      ∀ (C : Cover M) (P : Pairing M), Admissible M C P → PositiveMetric P → Events P)
    (h : ((fastProfiles true).flatMap (fun t =>
      (fastProfiles false).flatMap (Delta.modelsFor t))).all check = true) :
    FiniteClaim sharedModels Admissible := by
  intro M hm C P ha hp
  obtain ⟨t,ht,hrest⟩ := List.mem_flatMap.mp hm
  obtain ⟨s,hs,hM⟩ := List.mem_flatMap.mp hrest
  have hmem : M ∈ (fastProfiles true).flatMap (fun t =>
      (fastProfiles false).flatMap (Delta.modelsFor t)) :=
    List.mem_flatMap.mpr ⟨t,profiles_mem_fast true t ht,
      List.mem_flatMap.mpr ⟨s,profiles_mem_fast false s hs,hM⟩⟩
  exact sound M (List.all_eq_true.mp h M hmem) C P ha hp

#print axioms profiles_mem_fast
#print axioms claim_of_fastProfiles
end CurvedDudeney.Epsilon
