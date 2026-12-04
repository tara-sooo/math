import CurvedDudeney.Delta.Generator

set_option autoImplicit false
namespace CurvedDudeney.Delta

/-- Independent relational semantics for allocating a run endpoint.
Fresh endpoints are ordinary degree-two, zero-charge sites; reuse is
allowed for any previously named eligible site of this placement. -/
inductive EndpointChoice (p : PartialModel) (triangle : Bool) (passes : List ℕ) :
    ℕ → PartialModel → Prop
  | reuse (i : ℕ) (hi : i < p.degrees.length)
      (side : p.placements[i]! = triangle) (degree : 2 ≤ p.degrees[i]!)
      (notPass : passes.contains i = false) :
      EndpointChoice p triangle passes i p
  | fresh : EndpointChoice p triangle passes p.degrees.length (addOrdinary p triangle)

theorem EndpointChoice.mem {p : PartialModel} {triangle : Bool}
    {passes : List ℕ} {i : ℕ} {q : PartialModel}
    (h : EndpointChoice p triangle passes i q) :
    (i, q) ∈ endpointOptions p triangle passes := by
  cases h with
  | reuse i hi side degree notPass =>
    exact endpointOptions_existing p triangle passes i hi (by
      simp [side]
      exact ⟨by simpa using degree, by simpa using notPass⟩)
  | fresh => exact endpointOptions_fresh p triangle passes

/-- The complete normalized one/two-pass inventories from R3 §3.2.
The geometrical proof that every straight run has this form is separate. -/
inductive RunPattern : List ℕ → List ℕ → List ℕ → Prop
  | one (x : ℕ) : RunPattern [x] [x] []
  | twoSame (x y : ℕ) : RunPattern [x,y] [x,y] []
  | twoSameRev (x y : ℕ) : RunPattern [x,y] [y,x] []
  | twoSplit (x y : ℕ) : RunPattern [x,y] [x] [y]
  | twoSplitRev (x y : ℕ) : RunPattern [x,y] [y] [x]

theorem RunPattern.mem {passes plus minus : List ℕ}
    (h : RunPattern passes plus minus) : (plus, minus) ∈ runPatterns passes := by
  cases h <;> simp [runPatterns]

def appendRun (p : PartialModel) (row a b : ℕ) (plus minus : List ℕ) : PartialModel :=
  { p with leaves := p.leaves ++
      runLeaves row true (a :: plus ++ [b]) ++
      runLeaves row false (b :: minus.reverse ++ [a]) }

/-- One relational extension of the same numerical model, without
a membership premise about the executable generator. -/
inductive RunChoice (row : ℕ) (p : PartialModel) (passes : List ℕ) :
    PartialModel → Prop
  | mk (a b : ℕ) (p₁ p₂ : PartialModel) (plus minus : List ℕ)
      (ha : EndpointChoice p p.placements[passes.head!]! passes a p₁)
      (hb : EndpointChoice p₁ p.placements[passes.head!]! passes b p₂)
      (hab : a < b) (hp : RunPattern passes plus minus) :
      RunChoice row p passes (appendRun p₂ row a b plus minus)

theorem RunChoice.mem {row : ℕ} {p q : PartialModel} {passes : List ℕ}
    (h : RunChoice row p passes q) : q ∈ extendRun p row passes := by
  cases h with
  | mk a b p₁ p₂ plus minus ha hb hab hp =>
    exact extendRun_complete p p₁ p₂ row passes plus minus a b ha.mem hb.mem hab hp.mem

inductive RunDerivation : ℕ → PartialModel → List (List ℕ) → PartialModel → Prop
  | nil (row : ℕ) (p : PartialModel) : RunDerivation row p [] p
  | step (row : ℕ) (p q m : PartialModel) (r : List ℕ) (rs : List (List ℕ))
      (one : RunChoice row p r q) (rest : RunDerivation (row+1) q rs m) :
      RunDerivation row p (r :: rs) m

theorem RunDerivation.mem {row : ℕ} {p q : PartialModel} {rs : List (List ℕ)}
    (h : RunDerivation row p rs q) : q ∈ extendRuns row p rs := by
  induction h with
  | nil row p => simp [extendRuns]
  | step row p q m r rs one _ ih =>
    exact extendRuns_step row p q r rs m one.mem ih

def planBase (t s : Profile) (ft fs : ℕ) : PartialModel :=
  joinProfiles (baseProfile true t ft) (baseProfile false s fs)

def planPasses (t s : Profile) (ft fs : ℕ) : List ℕ :=
  (List.range ft).map (fun i => t.sites.length + i) ++
  (List.range fs).map (fun i => (baseProfile true t ft).degrees.length + s.sites.length + i)

def planLayouts (t s : Profile) (ft fs : ℕ) : List (List (List ℕ)) :=
  [(planPasses t s ft fs).map (fun x => [x])] ++
    (if ft == 2 || fs == 2 then [[planPasses t s ft fs]] else [])

inductive RunLayout (t s : Profile) (ft fs : ℕ) : List (List ℕ) → Prop
  | separate : RunLayout t s ft fs ((planPasses t s ft fs).map (fun x => [x]))
  | joined (h : ft = 2 ∨ fs = 2) : RunLayout t s ft fs [planPasses t s ft fs]

theorem RunLayout.mem {t s : Profile} {ft fs : ℕ} {rs : List (List ℕ)}
    (h : RunLayout t s ft fs rs) : rs ∈ planLayouts t s ft fs := by
  cases h with
  | separate => simp [planLayouts]
  | joined h =>
    rcases h with h | h <;> simp [planLayouts, h]

def finishModel (p : PartialModel) (runCount : ℕ) : Model :=
  ⟨p.degrees, p.charges, p.leaves, 7 + runCount, 2 + runCount⟩

/-- Completeness of the inner finite recursion for every accepted plan.
No premise is a membership assertion for the output model. -/
theorem modelsFor_complete (t s : Profile) (ft fs : ℕ) (rs : List (List ℕ))
    (q : PartialModel)
    (hft : ft ≤ min t.triples 2) (hfs : fs ≤ min s.triples (2-ft))
    (hpass : passFilter t s ft fs = true)
    (layout : RunLayout t s ft fs rs)
    (runs : RunDerivation 7 (planBase t s ft fs) rs q)
    (hfinal : finalFilter q = true) :
    finishModel q rs.length ∈ modelsFor t s := by
  unfold modelsFor
  apply List.mem_flatMap.mpr
  refine ⟨ft, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨fs, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hpass⟩, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨rs, layout.mem, ?_⟩
  apply List.mem_map.mpr
  exact ⟨q, List.mem_filter.mpr ⟨runs.mem, hfinal⟩, rfl⟩

/-- Model-generation coverage for relational finite plans and concrete
owner labelings. The remaining geometrical coverage obligation is to derive
such a plan and all its filters from the actual saturated diagram, not to
prove a second enumeration theorem about an unrelated list. -/
theorem generatedModels_complete (t s : Profile) (ft fs : ℕ) (rs : List (List ℕ))
    (q : PartialModel)
    (ht : t ∈ profiles true) (hs : s ∈ profiles false)
    (hft : ft ≤ min t.triples 2) (hfs : fs ≤ min s.triples (2-ft))
    (hpass : passFilter t s ft fs = true)
    (layout : RunLayout t s ft fs rs)
    (runs : RunDerivation 7 (planBase t s ft fs) rs q)
    (hfinal : finalFilter q = true) :
    finishModel q rs.length ∈ generatedModels := by
  unfold generatedModels
  apply List.mem_flatMap.mpr
  refine ⟨t, ht, ?_⟩
  apply List.mem_flatMap.mpr
  exact ⟨s, hs, modelsFor_complete t s ft fs rs q hft hfs hpass layout runs hfinal⟩

end CurvedDudeney.Delta
