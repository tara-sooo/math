import CurvedDudeney.Epsilon.FastUniverse

set_option autoImplicit false
namespace CurvedDudeney.Epsilon

/-- The local owner test from Delta.ownerTest. -/
def ownerStep (s : Delta.ExteriorSite) (prev a : ℕ) : Bool :=
  if s.ports = 0 then a == prev else a != prev

/-- Enforce the local owner constraint during construction, not after
constructing all 3^n complete words. The cyclic closing edge and tip
constraints are still checked by the original ownerTest. -/
def ownerContinuations : List Delta.ExteriorSite → ℕ → List (List ℕ)
  | [], _ => [[]]
  | s :: ss, prev =>
    ([0,1,2].filter (ownerStep s prev)).flatMap fun a =>
      (ownerContinuations ss a).map (fun rest => a :: rest)

def ownerCandidates (sites : List Delta.ExteriorSite) : List (List ℕ) :=
  ([0,1,2] : List ℕ).flatMap (ownerContinuations sites)

theorem tuples_properties {α : Type} (alphabet : List α) (n : ℕ)
    (xs : List α) (h : xs ∈ Delta.tuples alphabet n) :
    xs.length = n ∧ ∀ x ∈ xs, x ∈ alphabet := by
  induction n generalizing xs with
  | zero =>
    have he : xs = [] := by simpa [Delta.tuples] using h
    subst xs
    simp
  | succ n ih =>
    simp only [Delta.tuples,List.mem_flatMap,List.mem_map] at h
    obtain ⟨a,ha,rest,hr,rfl⟩ := h
    obtain ⟨hl,hm⟩ := ih rest hr
    refine ⟨by simp [hl],?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hm x hx

theorem ownerContinuations_subset (sites : List Delta.ExteriorSite) (prev : ℕ)
    (owners : List ℕ) (h : owners ∈ ownerContinuations sites prev) :
    owners ∈ Delta.tuples [0,1,2] sites.length := by
  induction sites generalizing prev owners with
  | nil => simpa [ownerContinuations,Delta.tuples] using h
  | cons s ss ih =>
    simp only [ownerContinuations,List.mem_flatMap,List.mem_filter,List.mem_map] at h
    obtain ⟨a,ha,rest,hr,rfl⟩ := h
    simp only [List.length_cons,Delta.tuples,List.mem_flatMap,List.mem_map]
    exact ⟨a,ha.1,rest,ih a rest hr,rfl⟩

theorem ownerContinuations_complete (sites : List Delta.ExteriorSite)
    (prev : ℕ) (owners : List ℕ)
    (hlen : owners.length = sites.length)
    (halph : ∀ x ∈ owners, x ∈ ([0,1,2] : List ℕ))
    (hadj : ∀ i (hi : i < sites.length),
      ownerStep sites[i] (if i = 0 then prev else owners[i-1]!) owners[i]! = true) :
    owners ∈ ownerContinuations sites prev := by
  induction sites generalizing prev owners with
  | nil =>
    have he : owners = [] := List.length_eq_zero_iff.mp hlen
    subst owners
    simp [ownerContinuations]
  | cons s ss ih =>
    cases owners with
    | nil => simp at hlen
    | cons a rest =>
      have ha : a ∈ ([0,1,2] : List ℕ) := halph a (by simp)
      have h0 : ownerStep s prev a = true := by
        have h := hadj 0 (by simp)
        simpa [List.getElem!_cons_zero] using h
      have hl : rest.length = ss.length := by simpa using hlen
      have hm : ∀ x ∈ rest, x ∈ ([0,1,2] : List ℕ) :=
        fun x hx => halph x (by simp [hx])
      have ht : ∀ i (hi : i < ss.length),
          ownerStep ss[i] (if i = 0 then a else rest[i-1]!) rest[i]! = true := by
        intro i hi
        have h := hadj (i+1) (by simpa using hi)
        cases i with
        | zero =>
          simpa [List.getElem!_cons_succ,List.getElem!_cons_zero] using h
        | succ i =>
          simpa [List.getElem!_cons_succ] using h
      simp only [ownerContinuations,List.mem_flatMap,List.mem_filter,List.mem_map]
      exact ⟨a,⟨ha,h0⟩,rest,ih a rest hl hm ht,rfl⟩

theorem cyclicPrev_eq (n i : ℕ) (hi : i < n) :
    (i+n-1) % n = if i = 0 then n-1 else i-1 := by
  cases i with
  | zero =>
    simp only [Nat.zero_add,if_true]
    exact Nat.mod_eq_of_lt (by omega)
  | succ i =>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    rw [show i+1+n-1 = i+n by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem ownerCandidates_complete (triangle : Bool) (sites : List Delta.ExteriorSite)
    (owners : List ℕ) (hm : owners ∈ Delta.tuples [0,1,2] sites.length)
    (h : Delta.ownerTest triangle sites owners = true) :
    owners ∈ ownerCandidates sites := by
  obtain ⟨hl,ha⟩ := tuples_properties [0,1,2] sites.length owners hm
  let prev := owners[sites.length-1]!
  have hp : prev ∈ ([0,1,2] : List ℕ) := by
    cases hs : sites with
    | nil =>
      have he : owners = [] := List.length_eq_zero_iff.mp (by simpa [hs] using hl)
      simp [prev,hs,he,List.getElem!_nil]
    | cons a rest =>
      have hb : sites.length-1 < owners.length := by
        rw [hl,hs]
        simp
      unfold prev
      rw [getElem!_pos owners (sites.length-1) hb]
      exact ha _ (List.getElem_mem ..)
  have hfirst : (List.range sites.length).all (fun i =>
      match sites[i]? with
      | none => false
      | some s => ownerStep s owners[(i+sites.length-1)%sites.length]! owners[i]!) = true := by
    simp only [Delta.ownerTest,Bool.and_eq_true] at h
    exact h.1
  have hadj : ∀ i (hi : i < sites.length),
      ownerStep sites[i] (if i = 0 then prev else owners[i-1]!) owners[i]! = true := by
    intro i hi
    have ht := List.all_eq_true.mp hfirst i (List.mem_range.mpr hi)
    rw [List.getElem?_eq_getElem hi] at ht
    change ownerStep sites[i] owners[(i+sites.length-1)%sites.length]! owners[i]! = true at ht
    rw [cyclicPrev_eq sites.length i hi] at ht
    by_cases hz : i = 0
    · simpa [hz,prev] using ht
    · simpa [hz] using ht
  unfold ownerCandidates
  exact List.mem_flatMap.mpr ⟨prev,hp,ownerContinuations_complete sites prev owners hl ha hadj⟩

theorem ownerCandidates_subset (sites : List Delta.ExteriorSite) (owners : List ℕ)
    (h : owners ∈ ownerCandidates sites) :
    owners ∈ Delta.tuples [0,1,2] sites.length := by
  obtain ⟨prev,_,hp⟩ := List.mem_flatMap.mp h
  exact ownerContinuations_subset sites prev owners hp

theorem ownerAny_eq (triangle : Bool) (sites : List Delta.ExteriorSite) :
    (ownerCandidates sites).any (Delta.ownerTest triangle sites) =
      (Delta.tuples [0,1,2] sites.length).any (Delta.ownerTest triangle sites) := by
  have he :
      ((ownerCandidates sites).any (Delta.ownerTest triangle sites) = true) ↔
      ((Delta.tuples [0,1,2] sites.length).any (Delta.ownerTest triangle sites) = true) := by
    constructor
    · intro h
      obtain ⟨owners,hm,ht⟩ := List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨owners,ownerCandidates_subset sites owners hm,ht⟩
    · intro h
      obtain ⟨owners,hm,ht⟩ := List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨owners,ownerCandidates_complete triangle sites owners hm ht,ht⟩
  cases h₁ : (ownerCandidates sites).any (Delta.ownerTest triangle sites) <;>
    cases h₂ : (Delta.tuples [0,1,2] sites.length).any (Delta.ownerTest triangle sites) <;>
    simp_all

def acceptProfileFast (triangle : Bool) (w : List SideWord) : Option Delta.Profile :=
  let sites := Delta.exteriorSites triangle w
  if (ownerCandidates sites).any (Delta.ownerTest triangle sites) then
    some ⟨sites,4-(sites.map Delta.ExteriorSite.ports).sum⟩
  else none

theorem acceptProfileFast_eq (triangle : Bool) (w : List SideWord) :
    acceptProfileFast triangle w = acceptProfile triangle w := by
  simp only [acceptProfileFast,acceptProfile,ownerAny_eq]

def profilesStartingFast (triangle : Bool) (a : SideWord) : List Delta.Profile :=
  if Delta.sideCost a ≤ 4 then
    ((((budgetTuples (Delta.sideOptions triangle) (if triangle then 2 else 3)
      (4-Delta.sideCost a)).map (fun xs => a::xs)).filter acceptWord).filterMap
        (acceptProfileFast triangle))
  else []

theorem profilesStartingFast_eq (triangle : Bool) (a : SideWord) :
    profilesStartingFast triangle a = profilesStarting triangle a := by
  have h : acceptProfileFast triangle = acceptProfile triangle :=
    funext (acceptProfileFast_eq triangle)
  simp only [profilesStartingFast,profilesStarting,h]

#print axioms ownerAny_eq
#print axioms profilesStartingFast_eq

end CurvedDudeney.Epsilon
