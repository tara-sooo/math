import CurvedDudeney.Delta.RoundTwoCover

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open scoped BigOperators Classical

section Names
variable {D : Three} {G : RetainedDiagram D} {M : Model}
  (name : Fin M.degrees.length ↪ DiagramSite G)

/-- Partial inverse to the actual named-site embedding. Artificial sites
are distinguished by tags in the dependent sum, never by coordinates. -/
def nameAt (c : Placement) (s : Fin (G.siteCount c)) : Option ℕ := by
  classical
  exact if h : ∃ i, name i = (⟨c,s⟩ : DiagramSite G) then
    some (Classical.choose h).val else none

theorem nameAt_exact (c : Placement) (s : Fin (G.siteCount c)) (n : ℕ) :
    nameAt name c s = some n ↔ ∃ i, i.val = n ∧ name i = (⟨c,s⟩ : DiagramSite G) := by
  classical
  unfold nameAt
  split
  · rename_i h
    constructor
    · intro he
      exact ⟨Classical.choose h, Option.some.inj he, Classical.choose_spec h⟩
    · rintro ⟨i,hi,hs⟩
      have he : Classical.choose h = i :=
        name.injective ((Classical.choose_spec h).trans hs.symm)
      rw [he,hi]
  · rename_i h
    constructor
    · intro he
      contradiction
    · rintro ⟨i,_,hi⟩
      exact (h ⟨i,hi⟩).elim

theorem nameAt_injective (c d : Placement) (s : Fin (G.siteCount c))
    (t : Fin (G.siteCount d)) (n : ℕ)
    (hs : nameAt name c s = some n) (ht : nameAt name d t = some n) :
    (⟨c,s⟩ : DiagramSite G) = ⟨d,t⟩ := by
  obtain ⟨i,hi,he⟩ := (nameAt_exact name c s n).1 hs
  obtain ⟨j,hj,hf⟩ := (nameAt_exact name d t n).1 ht
  have hij : i = j := Fin.ext (hi.trans hj.symm)
  exact he.symm.trans (hij ▸ hf)

theorem nameAt_inRange (c : Placement) (s : Fin (G.siteCount c)) (n : ℕ)
    (h : nameAt name c s = some n) : n < M.degrees.length := by
  obtain ⟨i,hi,_⟩ := (nameAt_exact name c s n).1 h
  rw [← hi]
  exact i.isLt

theorem nameAt_allNames (n : ℕ) (h : n < M.degrees.length) :
    ∃ c s, nameAt name c s = some n := by
  let i : Fin M.degrees.length := ⟨n,h⟩
  exact ⟨(name i).1,(name i).2,(nameAt_exact name _ _ n).2 ⟨i,rfl,rfl⟩⟩

theorem coverAt_val (i : Fin M.degrees.length) :
    (coverFromComponents (fun j => name j)).blockAt i.val =
      ((coverFromComponents (fun j => name j)).block i).val := by
  unfold Cover.blockAt
  rw [dif_pos i.isLt]

/-- The exact coverActual field of CertifiedFiniteWitness follows
from the named-site injection and the actual graph, not from a guessed
partition of the numerical model. -/
theorem nameAt_coverActual (c d : Placement) (s : Fin (G.siteCount c))
    (t : Fin (G.siteCount d)) (n m : ℕ)
    (hs : nameAt name c s = some n) (ht : nameAt name d t = some m) :
    ((coverFromComponents (fun j => name j)).blockAt n =
      (coverFromComponents (fun j => name j)).blockAt m ↔
      sameComponent G (⟨c,s⟩ : DiagramSite G) ⟨d,t⟩) := by
  obtain ⟨i,hi,he⟩ := (nameAt_exact name c s n).1 hs
  obtain ⟨j,hj,hf⟩ := (nameAt_exact name d t m).1 ht
  rw [← hi, ← hj, coverAt_val name i, coverAt_val name j]
  constructor
  · intro h
    rw [← he,← hf]
    exact (coverFromComponents_correct (fun k => name k) i j).1 (Fin.ext h)
  · intro h
    rw [← he,← hf] at h
    exact congrArg Fin.val ((coverFromComponents_correct (fun k => name k) i j).2 h)

end Names

section Charge
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
  (P : RetainedProvenance B G O)

/-- The retained corners incident to a physical site, counted by their
intrinsic occurrence IDs. Parallel edges of the vertex graph are retained. -/
def siteCorners (c : Placement) (s : Fin (G.siteCount c)) : Finset (Fin G.edgeCount) :=
  Finset.univ.filter fun e => G.site c e true = s

def cornerWeight (e : Fin G.edgeCount) : ℝ := 6 * P.angle e / Real.pi - 6

def siteWeight (c : Placement) (s : Fin (G.siteCount c)) : ℝ :=
  ∑ e ∈ siteCorners c s, cornerWeight P e

/-- Unnamed degree-two sites have zero shifted-angle charge when the
two retained sector angles add to 2pi. The more general formula also
accounts for the omitted straight sectors at genuine passes. -/
theorem siteWeight_of_sector_sum (c : Placement) (s : Fin (G.siteCount c))
    (wedge : ℝ) (omitted : ℕ)
    (hsum : (∑ e ∈ siteCorners c s, P.angle e) + (omitted : ℝ)*Real.pi = wedge) :
    siteWeight P c s = 6 * wedge / Real.pi -
      6 * ((siteCorners c s).card + omitted : ℕ) := by
  unfold siteWeight cornerWeight
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have he : (∑ e ∈ siteCorners c s, 6 * P.angle e / Real.pi) =
      6 * (∑ e ∈ siteCorners c s, P.angle e) / Real.pi := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [he]
  push_cast
  field_simp [Real.pi_ne_zero]
  nlinarith only [hsum]

/-- Unsigned weights on a component in one placement. The final charge
uses positive source and negative target sign. -/
def componentWeight (x : DiagramSite G) (c : Placement) : ℝ := by
  classical
  exact ∑ s : Fin (G.siteCount c),
    if sameComponent G x (⟨c,s⟩ : DiagramSite G) then siteWeight P c s else 0

theorem componentWeight_sum_edges (x : DiagramSite G) (c : Placement) :
    componentWeight P x c =
      ∑ e : Fin G.edgeCount,
        if sameComponent G x (⟨c,G.site c e true⟩ : DiagramSite G) then cornerWeight P e else 0 := by
  classical
  unfold componentWeight
  calc
    _ = ∑ s : Fin (G.siteCount c), ∑ e : Fin G.edgeCount,
      if sameComponent G x (⟨c,s⟩ : DiagramSite G) ∧ G.site c e true = s then
        cornerWeight P e else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : sameComponent G x (⟨c,s⟩ : DiagramSite G)
      · simp [hs,siteWeight,siteCorners,Finset.sum_filter]
      · simp [hs]
    _ = ∑ e : Fin G.edgeCount, ∑ s : Fin (G.siteCount c),
      if sameComponent G x (⟨c,s⟩ : DiagramSite G) ∧ G.site c e true = s then
        cornerWeight P e else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_eq_single (G.site c e true)]
      · simp
      · intro s _ hs
        simp [Ne.symm hs]
      · intro hs
        exact (hs (Finset.mem_univ _)).elim

/-- The source and target contributions of each intrinsic corner cancel
within its actual vertex-graph component, including artificial tags. -/
theorem componentWeight_balance (x : DiagramSite G) :
    componentWeight P x .source - componentWeight P x .target = 0 := by
  rw [componentWeight_sum_edges, componentWeight_sum_edges]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro e _
  have h := congruent_slot_component P e true
  have he : sameComponent G x ⟨.source,G.site .source e true⟩ ↔
      sameComponent G x ⟨.target,G.site .target e true⟩ :=
    ⟨fun hs => sameComponent_trans hs h,
      fun ht => sameComponent_trans ht (sameComponent_symm h)⟩
  rw [he]

end Charge

end CurvedDudeney.Delta
