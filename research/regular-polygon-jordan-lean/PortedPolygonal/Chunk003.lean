-- MODIFIED source layout, imports and proofs for Lean 4.32.2 by the RegularJordan port.
-- Based on Kaito Ariga, kanicoro0/regular-polygon-dissection, 757b4a18eea87584707afe09edc34cd3d36325cd.
-- Apache-2.0. See the vendor license and attribution.
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FunProp
import PortedPolygonal.Chunk000
import PortedPolygonal.Chunk002

section
-- Source: PolygonDissection/CellOwnerWitness.lean
-- import hoisted: import PolygonDissection.DissectionEdgeOwners
-- import hoisted: import PolygonDissection.FiniteClosedCover

open Set
namespace PolygonDissection.CellOwnerWitness
open LocalPolygonGeometry AffineSectorTransport CommonEdgeOwners CommonStraightChart
noncomputable section

/-- Keep the same boundary witnesses throughout, including their edge
intersection condition. Both actual and exterior boundaries have exactly
two boundary owners at every point outside the common raw vertex set.
The exterior is never assumed to be compact or a simple polygon. -/
theorem boundary_witness {I : Type*} [Fintype I]
    (X : Set Plane) (P : I → Set Plane)
    (hX : ProblemStatement.SimplePolygon X)
    (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ n : Option I → ℕ, ∃ v : ∀ i, Fin (n i) → Plane,
      (∀ i, 3 ≤ n i) ∧
      (∀ i, Function.Injective (v i)) ∧
      (∀ i, frontier (withExterior X P i) = ⋃ k, ProblemStatement.edge (v i) k) ∧
      (∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
        (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
        (x = v i l ∨ x = v i (ProblemStatement.next l))) ∧
      (∀ i p, (∀ j k, p ≠ v j k) → p ∈ frontier (withExterior X P i) →
        ∃ j k : Option I, j ≠ k ∧ ∀ l,
          p ∈ frontier (withExterior X P l) ↔ l = j ∨ l = k) := by
  classical
  let Q := withExterior X P
  have hext := exterior_data X hX.1.isClosed
    (SimplePolygonLocal.simple_polygon_regular_closed X hX)
  have hbnd (i : Option I) : ProblemStatement.SimpleBoundary (Q i) := by
    cases i with
    | none =>
      obtain ⟨n,hn,v,hv,hb,hs⟩ := hX.2.2
      exact ⟨n,hn,v,hv,hext.2.2.trans hb,hs⟩
    | some i => exact (hP i).2.2
  choose n hn v hv hb hs using hbnd
  obtain ⟨hc,hreg,hall,hpair⟩ := withExterior_data X P hX hP hcover hdis
  refine ⟨n,v,hn,hv,hb,hs,?_⟩
  intro i p hnov hp
  have hanchor : ∃ a : I, p ∈ frontier (P a) := by
    cases i with
    | some a => exact ⟨a,hp⟩
    | none =>
      change p ∈ frontier ((interior X)ᶜ) at hp
      rw [hext.2.2, hX.1.isClosed.frontier_eq] at hp
      have hpX : p ∈ ⋃ a, P a := hcover.symm ▸ hp.1
      obtain ⟨a,ha⟩ := mem_iUnion.mp hpX
      have hsub : P a ⊆ X := hcover ▸ subset_iUnion P a
      refine ⟨a,?_⟩
      rw [(hP a).1.isClosed.frontier_eq]
      exact ⟨ha,fun h => hp.2 (interior_mono hsub h)⟩
  obtain ⟨a,ha⟩ := hanchor
  obtain ⟨j,k,hjk,howners⟩ := raw_boundaries_exactly_two Q hc hreg hpair hall
    n hn v hv hb hs p hnov (some a) (hP a) ha
  have hj : p ∈ Q j := (howners j).mpr (Or.inl rfl)
  have hk : p ∈ Q k := (howners k).mpr (Or.inr rfl)
  have hf (b c : Option I) (hne : b ≠ c) (hpb : p ∈ Q b) (hpc : p ∈ Q c) :
      p ∈ frontier (Q b) := by
    have hd := (hpair (Ne.symm hne)).closure_left isOpen_interior
    rw [hreg c] at hd
    rw [(hc b).frontier_eq]
    exact ⟨hpb,fun hi => Set.disjoint_left.mp hd hpc hi⟩
  refine ⟨j,k,hjk,?_⟩
  intro l
  constructor
  · intro h
    apply (howners l).mp
    rw [(hc l).frontier_eq] at h
    exact h.1
  · intro h
    rcases h with h | h
    · rw [h]
      exact hf j k hjk hj hk
    · rw [h]
      exact hf k j (Ne.symm hjk) hk hj

/-- The raw boundary representation is unique at every point away from
its vertices. This is the first stage of the occurrence fiber. -/
theorem unique_raw_edge {n : ℕ} (v : Fin n → Plane) (B : Set Plane)
    (hb : B = ⋃ k, ProblemStatement.edge v k)
    (hs : ∀ k l, k ≠ l → ∀ x ∈ ProblemStatement.edge v k ∩ ProblemStatement.edge v l,
      (x = v k ∨ x = v (ProblemStatement.next k)) ∧
      (x = v l ∨ x = v (ProblemStatement.next l)))
    (p : Plane) (hp : p ∈ B) (hnov : ∀ k, p ≠ v k) :
    ∃! k, p ∈ ProblemStatement.edge v k := by
  rw [hb] at hp
  obtain ⟨k,hk⟩ := mem_iUnion.mp hp
  refine ⟨k,hk,?_⟩
  intro l hl
  by_contra hne
  rcases (hs l k hne p ⟨hl,hk⟩).1 with h | h
  · exact hnov l h
  · exact hnov (ProblemStatement.next l) h


/-- All-label exact subdivision data from the same vertex witness. -/
theorem all_exact_subdivisions {I : Type*} [Fintype I]
    (n : I → ℕ) (v : ∀ i, Fin (n i) → Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i)) :
    ∃ s : ∀ i, Fin (n i) → Finset ℝ,
      ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
        GeometricSubdivision.edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈
          (Finset.univ.biUnion (fun j => Finset.univ.image (v j))) := by
  classical
  let V : Finset Plane := Finset.univ.biUnion (fun j => Finset.univ.image (v j))
  have h (i : I) (k : Fin (n i)) :
      ∃ s : Finset ℝ, ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧
        GeometricSubdivision.edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V := by
    apply ExactEdgeSubdivision.plane_exact_parameters
    intro he
    exact SimplePolygonLocal.next_ne_self (hn i) k ((hv i he).symm)
  choose s hs using h
  exact ⟨s,hs⟩


/-- Both parameters are members of one finite set. The gap condition
forces the upper endpoint; no arbitrary second parameter is chosen. -/
abbrev ParamCell (s : Finset ℝ) :=
  {p : (↥s) × (↥s) // p.1.val < p.2.val ∧
    ∀ z ∈ s, ¬ (p.1.val < z ∧ z < p.2.val)}

def lower {s : Finset ℝ} (c : ParamCell s) : ℝ := c.val.1.val

def upper {s : Finset ℝ} (c : ParamCell s) : ℝ := c.val.2.val

def cellSet (a b : Plane) {s : Finset ℝ} (c : ParamCell s) : Set Plane :=
  GeometricSubdivision.edgePoint a b '' Icc (lower c) (upper c)

theorem edgePoint_injective (a b : Plane) (hab : a ≠ b) :
    Function.Injective (GeometricSubdivision.edgePoint a b) := by
  by_cases h : a.1 = b.1
  · have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h h2)
    exact (show Function.LeftInverse (fun p : Plane => (p.2-a.2)/(b.2-a.2))
      (GeometricSubdivision.edgePoint a b) from
      fun t => GeometricSubdivision.affine_parameter a.2 b.2 t h2).injective
  · exact (show Function.LeftInverse (fun p : Plane => (p.1-a.1)/(b.1-a.1))
      (GeometricSubdivision.edgePoint a b) from
      fun t => GeometricSubdivision.affine_parameter a.1 b.1 t h).injective

theorem cell_subset_edge (V : Finset Plane) (a b : Plane) (s : Finset ℝ)
    (hs : ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ GeometricSubdivision.edgePoint a b t ∈ V)
    (c : ParamCell s) : cellSet a b c ⊆ edgeSet a b := by
  have hl := (hs (lower c)).mp c.val.1.property
  have hu := (hs (upper c)).mp c.val.2.property
  rintro p ⟨t,ht,rfl⟩
  exact ⟨t,⟨le_trans hl.1 ht.1,le_trans ht.2 hu.2.1⟩,rfl⟩

/-- Exact parameters imply that removing the common vertices removes
precisely the two endpoints. The description works on arbitrary raw edges. -/
theorem cell_off_vertices (V : Finset Plane) (a b : Plane) (s : Finset ℝ)
    (hs : ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ GeometricSubdivision.edgePoint a b t ∈ V)
    (c : ParamCell s) :
    cellSet a b c \ (V : Set Plane) =
      GeometricSubdivision.edgePoint a b '' Ioo (lower c) (upper c) := by
  have hl := (hs (lower c)).mp c.val.1.property
  have hu := (hs (upper c)).mp c.val.2.property
  ext p
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,hn⟩
    refine ⟨t,⟨?_,?_⟩,rfl⟩
    · exact lt_of_le_of_ne ht.1 (fun h => hn (h ▸ hl.2.2))
    · exact lt_of_le_of_ne ht.2 (fun h => hn (h.symm ▸ hu.2.2))
  · rintro ⟨t,ht,rfl⟩
    refine ⟨⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩,?_⟩
    intro hv
    exact c.property.2 t ((hs t).mpr ⟨le_trans hl.1 ht.1.le,
      le_trans ht.2.le hu.2.1,hv⟩) ht

/-- All local topological hypotheses of the abstract pairing theorem
are supplied by the finite parameter cell, with no geometric matching. -/
theorem cell_topology (V : Finset Plane) (a b : Plane) (s : Finset ℝ)
    (hs : ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ GeometricSubdivision.edgePoint a b t ∈ V)
    (c : ParamCell s) :
    IsClosed (cellSet a b c) ∧
      IsPreconnected (cellSet a b c \ (V : Set Plane)) ∧
      (cellSet a b c \ (V : Set Plane)).Nonempty ∧
      closure (cellSet a b c \ (V : Set Plane)) = cellSet a b c := by
  have hcont : Continuous (GeometricSubdivision.edgePoint a b) :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have hclosed : IsClosed (cellSet a b c) := (isCompact_Icc.image hcont).isClosed
  have hlt : lower c < upper c := c.property.1
  refine ⟨hclosed,?_,?_,?_⟩
  · rw [cell_off_vertices V a b s hs c]
    exact isPreconnected_Ioo.image _ hcont.continuousOn
  · rw [cell_off_vertices V a b s hs c]
    exact (nonempty_Ioo.mpr hlt).image _
  · rw [cell_off_vertices V a b s hs c]
    apply le_antisymm
    · apply closure_minimal _ hclosed
      rintro p ⟨t,ht,rfl⟩
      exact ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩
    · rintro p ⟨t,ht,rfl⟩
      have ht' : t ∈ closure (Ioo (lower c) (upper c)) := by
        rw [closure_Ioo (ne_of_lt hlt)]
        exact ht
      exact hcont.continuousWithinAt.mem_closure_image ht'

/-- Within a single nondegenerate raw edge the closed cell containing
a nonvertex point is unique. Reuse the existing interval disjointness. -/
theorem unique_cell_on_raw (V : Finset Plane) (a b : Plane) (hab : a ≠ b)
    (s : Finset ℝ)
    (hs : ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ GeometricSubdivision.edgePoint a b t ∈ V)
    (ha : a ∈ V) (hb : b ∈ V) (p : Plane) (hp : p ∈ edgeSet a b)
    (hn : p ∉ V) : ∃! c : ParamCell s, p ∈ cellSet a b c := by
  have h0 : 0 ∈ s := (hs 0).mpr ⟨le_refl 0,zero_le_one,
    by simpa [GeometricSubdivision.edgePoint] using ha⟩
  have h1 : 1 ∈ s := (hs 1).mpr ⟨zero_le_one,le_refl 1,
    by simpa [GeometricSubdivision.edgePoint] using hb⟩
  obtain ⟨t,ht,rfl⟩ := hp
  obtain ⟨u,hu,w,hw,hut,htw,huw,hgap⟩ :=
    ExactEdgeSubdivision.closed_cell_cover s h0 h1 t ht.1 ht.2
  let c : ParamCell s := ⟨(⟨u,hu⟩,⟨w,hw⟩),huw,hgap⟩
  have hc : GeometricSubdivision.edgePoint a b t ∈ cellSet a b c :=
    ⟨t,⟨hut,htw⟩,rfl⟩
  have htopen (d : ParamCell s)
      (hd : GeometricSubdivision.edgePoint a b t ∈ cellSet a b d) :
      t ∈ Ioo (lower d) (upper d) := by
    have h : GeometricSubdivision.edgePoint a b t ∈ cellSet a b d \ (V : Set Plane) :=
      ⟨hd,hn⟩
    rw [cell_off_vertices V a b s hs d] at h
    obtain ⟨z,hz,he⟩ := h
    exact (edgePoint_injective a b hab he) ▸ hz
  refine ⟨c,hc,?_⟩
  intro d hd
  have hdc : (lower d,upper d) = (lower c,upper c) := by
    by_contra hne
    exact GeometricSubdivision.consecutive_interiors_disjoint s
      d.val.1.property d.val.2.property c.val.1.property c.val.2.property
      d.property.1 c.property.1 d.property.2 c.property.2 hne
      ⟨t,(htopen d hd).1,(htopen d hd).2,(htopen c hc).1,(htopen c hc).2⟩
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hdc)) (Subtype.ext (congrArg Prod.snd hdc))

/-- The lower parameter determines the cell; the pair representation
is only convenient for reusing the verified consecutive-cell lemma. -/
theorem lower_injective (s : Finset ℝ) :
    Function.Injective (lower : ParamCell s → ℝ) := by
  intro c d h
  have he : upper c = upper d := by
    rcases lt_trichotomy (upper c) (upper d) with hcd | he | hdc
    · exact False.elim (d.property.2 (upper c) c.val.2.property
        ⟨by
          change lower d < upper c
          rw [← h]
          exact c.property.1,hcd⟩)
    · exact he
    · exact False.elim (c.property.2 (upper d) d.val.2.property
        ⟨by
          change lower c < upper d
          rw [h]
          exact d.property.1,hdc⟩)
  apply Subtype.ext
  exact Prod.ext (Subtype.ext h) (Subtype.ext he)


/-- All cell occurrences retain their actual boundary and raw-edge indices. -/
abbrev Occurrence {I : Type*} (n : I → ℕ) (s : ∀ i, Fin (n i) → Finset ℝ) :=
  Σ i : I, Σ k : Fin (n i), ParamCell (s i k)

def occurrenceSet {I : Type*} {n : I → ℕ} (v : ∀ i, Fin (n i) → Plane)
    (s : ∀ i, Fin (n i) → Finset ℝ) (d : Occurrence n s) : Set Plane :=
  cellSet (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) d.2.2

/-- The original geometric hypotheses imply the unoriented twin on all
cell occurrences, including the exterior. Keep the actual boundary and
exact parameter witnesses for the subsequent face successor construction. -/
theorem dissection_cell_pairing {I : Type*} [Fintype I]
    (X : Set Plane) (P : I → Set Plane)
    (hX : ProblemStatement.SimplePolygon X)
    (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ n : Option I → ℕ, ∃ v : ∀ i, Fin (n i) → Plane,
    ∃ s : ∀ i, Fin (n i) → Finset ℝ,
      (∀ i, 3 ≤ n i) ∧
      (∀ i, Function.Injective (v i)) ∧
      (∀ i, frontier (withExterior X P i) = ⋃ k, ProblemStatement.edge (v i) k) ∧
      (∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
        (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
        (x = v i l ∨ x = v i (ProblemStatement.next l))) ∧
      (∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
        GeometricSubdivision.edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈
          (Finset.univ.biUnion (fun j => Finset.univ.image (v j)))) ∧
      ∃ twin : Occurrence n s → Occurrence n s, Function.Involutive twin ∧
        ∀ d, twin d ≠ d ∧ occurrenceSet v s (twin d) = occurrenceSet v s d ∧
          (twin d).1 ≠ d.1 := by
  classical
  obtain ⟨n,v,hn,hv,hb,hs,howners⟩ := boundary_witness X P hX hP hcover hdis
  obtain ⟨s,hex⟩ := all_exact_subdivisions n v hn hv
  refine ⟨n,v,s,hn,hv,hb,hs,hex,?_⟩
  let V : Finset Plane := Finset.univ.biUnion (fun i => Finset.univ.image (v i))
  let D := Occurrence n s
  let C : D → Set Plane := occurrenceSet v s
  let B : Option I → Set Plane := fun i => frontier (withExterior X P i)
  haveI : Finite D := by
    dsimp [D,Occurrence]
    infer_instance
  have hvmem (i : Option I) (k : Fin (n i)) : v i k ∈ V := by
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ i,Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩
  have hneq (i : Option I) (k : Fin (n i)) : v i k ≠ v i (ProblemStatement.next k) := by
    intro h
    exact SimplePolygonLocal.next_ne_self (hn i) k ((hv i h).symm)
  have hraw (d : D) (p : Plane) (hp : p ∈ C d) :
      p ∈ ProblemStatement.edge (v d.1) d.2.1 := by
    rw [ProblemStatement.edge, ← SimplePolygonLocal.edgeSet_eq_segment]
    exact cell_subset_edge V _ _ _ (hex d.1 d.2.1) d.2.2 hp
  have hmem (d : D) (p : Plane) (hp : p ∈ C d) : p ∈ B d.1 := by
    change p ∈ frontier (withExterior X P d.1)
    rw [hb d.1]
    exact mem_iUnion.mpr ⟨d.2.1,hraw d p hp⟩
  have htop (d : D) : IsClosed (C d) ∧
      IsPreconnected (C d \ (V : Set Plane)) ∧
      (C d \ (V : Set Plane)).Nonempty ∧
      closure (C d \ (V : Set Plane)) = C d :=
    cell_topology V _ _ _ (hex d.1 d.2.1) d.2.2
  have hfiber (i : Option I) (p : Plane) (hpV : p ∉ (V : Set Plane))
      (hp : p ∈ B i) : ∃! d : D, d.1 = i ∧ p ∈ C d := by
    have hnov := DissectionEdgeOwners.raw_vertex_union_avoidance n v p hpV
    obtain ⟨k,hk,hku⟩ := unique_raw_edge (v i) (B i) (hb i) (hs i) p hp (hnov i)
    have hk' : p ∈ edgeSet (v i k) (v i (ProblemStatement.next k)) := by
      simpa only [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment] using hk
    obtain ⟨c,hc,hcu⟩ := unique_cell_on_raw V _ _ (hneq i k) (s i k) (hex i k)
      (hvmem i k) (hvmem i (ProblemStatement.next k)) p hk' hpV
    refine ⟨⟨i,⟨k,c⟩⟩,⟨rfl,hc⟩,?_⟩
    intro d hd
    rcases d with ⟨j,l,e⟩
    obtain ⟨hj,hd⟩ := hd
    change j = i at hj
    subst j
    have hl : l = k := hku l (hraw ⟨i,⟨l,e⟩⟩ p hd)
    subst l
    have he : e = c := hcu e hd
    subst e
    rfl
  exact FiniteClosedCover.cell_partner_of_two_owners (V : Set Plane) C B
    (fun d : D => d.1)
    (fun d => (htop d).1)
    (fun d => (htop d).2.1)
    (fun d => (htop d).2.2.1)
    (fun d => (htop d).2.2.2)
    hmem hfiber
    (fun i p hpV hp => howners i p
      (DissectionEdgeOwners.raw_vertex_union_avoidance n v p hpV) hp)

end
end PolygonDissection.CellOwnerWitness
end

section
-- Source: PolygonDissection/Research/CornerDeletion/Shares.lean
-- import hoisted: import PolygonDissection.Research.CornerDeletion.Regular

/-! # The cost of one component carrying regular corners

The angle constraint allows only integral differences of twice the
corner shares. Bézout controls their common denominator. This argument
also records the gain on mixed components when the budget exceeds the gcd. -/

namespace PolygonDissection.Research.CornerDeletion
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable {u v : E → V} {P Q : Finset V} {w : E → ℝ} {turn : V → ℝ}

/-- Integrality of total turn difference, without any connectivity
assumption and even if the deleted set is empty. -/
theorem CornerBalance.integral_turn (h : CornerBalance u v P Q w turn) :
    ∃ z : ℤ, (∑ x ∈ P, turn x) - (∑ x ∈ Q, turn x) = (z : ℝ) := by
  obtain ⟨z,hz⟩ := integral_sum (remaining u v P) (charge u v P w (oppositeTurn Q turn))
    (fun _ hc => charge_integral u v P w (oppositeTurn Q turn) h.away h.local_integral hc)
  rw [sum_charge _ _ _ _ _ h.away,h.total] at hz
  refine ⟨P.card - z,?_⟩
  push_cast
  linarith

theorem CornerBalance.component_turn (h : CornerBalance u v P Q w turn) (r : V) :
    ∃ z : ℤ, (∑ x ∈ component u v r ∩ P, turn x) -
      (∑ x ∈ component u v r ∩ Q, turn x) = (z : ℝ) := by
  obtain ⟨z,hz⟩ := (h.restrict r).integral_turn
  rw [sum_onComponent,sum_onComponent] at hz
  exact ⟨z,hz⟩

variable {m n : ℕ} {x y a b : ℝ}

/-- A positive number integral after scaling by either of two natural
numbers is at least the reciprocal of their gcd. -/
theorem one_le_gcd_mul (hm : 0 < m) (hx : 0 < x)
    (mx : ∃ i : ℤ, (m : ℝ) * x = i) (nx : ∃ j : ℤ, (n : ℝ) * x = j) :
    1 ≤ (m.gcd n : ℝ) * x := by
  obtain ⟨i,hi⟩ := mx
  obtain ⟨j,hj⟩ := nx
  have bez := congrArg (fun t : ℤ => (t : ℝ)) (Nat.gcd_eq_gcd_ab m n)
  -- The coercion under congrArg is already reduced in Lean 4.32.2.
  push_cast at bez
  have eq : (m.gcd n : ℝ) * x = ((i * m.gcdA n + j * m.gcdB n : ℤ) : ℝ) := by
    rw [bez]
    push_cast
    rw [← hi,← hj]
    ring
  have pos : 0 < (m.gcd n : ℝ) * x :=
    mul_pos (by exact_mod_cast Nat.gcd_pos_of_pos_left n hm) hx
  rw [eq] at pos ⊢
  have hz := Int.cast_pos.mp pos
  exact_mod_cast (show 1 ≤ i * m.gcdA n + j * m.gcdB n from hz)

private theorem ordered_share (hm : 0 < m) (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 < y)
    (mx : ∃ i : ℤ, (m : ℝ) * x = i) (ny : ∃ j : ℤ, (n : ℝ) * y = j)
    (diff : ∃ z : ℤ, 2 * y - 2 * x = (z : ℝ))
    (hb : (n.gcd 2 : ℝ) ≤ b) (order : x ≤ y) :
    1 ≤ (m.gcd n : ℝ) * x + b * (y - x) := by
  obtain ⟨z,hz⟩ := diff
  rcases hx.eq_or_lt with eq|pos
  · subst x
    have base := one_le_gcd_mul (n := 2) hn hy ny ⟨z,by push_cast; linarith⟩
    simpa using base.trans (mul_le_mul_of_nonneg_right hb hy.le)
  rcases order.eq_or_lt with rfl|lt
  · simpa using one_le_gcd_mul hm pos mx ny
  have zg : 1 ≤ z := (Int.cast_pos (R := ℝ)).mp (by linarith)
  have gap : 1 ≤ (z : ℝ) := by exact_mod_cast zg
  obtain ⟨i,hi⟩ := mx
  obtain ⟨j,hj⟩ := ny
  have small := one_le_gcd_mul (n := n) hm (show 0 < 2 * x by positivity)
    ⟨2*i,by push_cast; rw [←hi]; ring⟩
    ⟨2*j-n*z,by push_cast; rw [←hj,←hz]; ring⟩
  have bone : 1 ≤ b := le_trans (by exact_mod_cast Nat.gcd_pos_of_pos_left 2 hn) hb
  linarith [mul_le_mul_of_nonneg_right bone (sub_nonneg.mpr lt.le)]

/-- A single inequality covers pure and mixed components. The coefficient
of the minimum accounts for strictness on mixed components. There is no
upper bound on either share in this lemma. -/
theorem share_bound (hm : 0 < m) (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y) (pos : 0 < x + y)
    (mx : ∃ i : ℤ, (m : ℝ) * x = i) (ny : ∃ j : ℤ, (n : ℝ) * y = j)
    (diff : ∃ z : ℤ, 2 * x - 2 * y = (z : ℝ))
    (ha : (m.gcd 2 : ℝ) ≤ a) (hb : (n.gcd 2 : ℝ) ≤ b) :
    1 + (a + b - m.gcd n) * min x y ≤ a * x + b * y := by
  rcases le_total x y with lo|lo
  · rw [min_eq_left lo]
    obtain ⟨z,hz⟩ := diff
    have h := ordered_share hm hn hx (by linarith : 0 < y) mx ny
      ⟨-z,by push_cast; linarith⟩ hb lo
    linarith
  · rw [min_eq_right lo,Nat.gcd_comm m n]
    linarith [ordered_share hn hm hy (by linarith : 0 < x) ny mx diff ha lo]

end
end PolygonDissection.Research.CornerDeletion
end

section
-- Source: PolygonDissection/Research/RowGraph/RowCost.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.ShorePin

/-! # Both sharp inequalities from a relative rank estimate

The excess beyond the minimum has even size. At the minimum, if
there is at most one pair of crossings and no odd closed circuit,
every occupied shore must have an even-marked return. -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class
variable {α : ℝ} (o : W.Ordered α)

local notation "M" => W.tally WalkData.marks
local notation "X" => W.crossings
local notation "C" => W.loops.card
local notation "L" => (W.sides false + W.sides true)
local notation "T" => W.toll
local notation "Y" => (W.oddEnds false + W.oddEnds true)
local notation "O" => W.oddCycles

theorem closed_price : W.circuits + O ≤ 2 * C := by
  have h := W.closed_count.1
  unfold circuits
  split
  · next s =>
    have z := W.odd_cycles_zero.mpr s.1
    have := W.has_loop.mp s.2
    omega
  omega

theorem odd_total (zero : W.NoCrossing) : (Y + O) % 2 = M % 2 := by
  rw [← W.odd_split]
  exact (congrArg (fun n : ℕ => n % 2) (sum_congr rfl (fun c _ => WalkData.odd_eq _ (zero c)))).trans
    (sum_nat_mod univ 2 (fun c => (W.record c).marks)).symm

include o

theorem returns_le (k) : X + W.oddEnds k ≤ W.sides k := by
  have := (W.counted o k).2
  have := (W.signs_count k).1
  omega

theorem cross_eq_zero (z : X = 0) : W.NoCrossing := by
  have e : W.tally WalkData.crosses = 0 := by rw [(W.counted o false).1,z,mul_zero]
  exact fun c => sum_eq_zero_iff.mp e c (mem_univ _)

variable (conn : W.Connected) (irr : Irrational α)
include conn irr

theorem minimum_cost {k} (m : W.Meets k) :
    2 * C + L + 2*T ≤ M + 2 ∧
    (2 * C + L + 2*T = M + 2 → X + T ≤ 1 → O = 0 →
      ∀ j, W.Meets j → X + W.oddEnds j < W.sides j) := by
  have other (j) (p : W.Meets j) : W.Both ↔ W.Meets (!j) := by
    cases j <;> simp [Both,p]
  constructor
  · have rank := (W.loops_bound o conn m).1
    have pins := (W.shore_bound o conn m).1
    rw [toll]
    split
    · next h => rw [if_pos ((other k m).mp h.1)] at pins; omega
    omega
  intro low few even j present
  rw [add_comm]
  apply (W.shore_bound o conn present).2 _ even irr
  by_cases b : W.Both
  · rw [if_pos ((other _ present).mp b)]
    have z := W.toll_pos b
    omega
  rw [if_neg (mt (other _ present).mpr b)]
  have := W.pure_count b
  omega

theorem symmetric {k} (m : W.Meets k) :
    X + Y + 2 * C + 2 * T ≤ M + O := by
  obtain ⟨cost,exit⟩ := W.minimum_cost o conn irr m
  have a := W.returns_le o false
  have b := W.returns_le o true
  have par := W.marks_mod o
  have even (z : X = 0) := W.odd_total (W.cross_eq_zero o z)
  have miss (eq : 2 * C + L + 2*T = M + 2) (small : X ≤ 1) (e : O = 0) :
      2*X + Y < L := by
    have few : X + T ≤ 1 := by unfold toll; split_ifs <;> omega
    have := exit eq few e k m
    cases k <;> omega
  omega

theorem side_cost (m : W.Both) (k : Bool) :
    W.sides (!k) + W.oddEnds k + 2 * C + T ≤ M + O := by
  have p : W.Meets k := by cases k;exact m.1;exact m.2
  obtain ⟨cost,exit⟩ := W.minimum_cost o conn irr p
  have a := W.returns_le o k
  have par := W.marks_mod o
  have split : W.sides (!k) + W.sides k = L := by cases k <;> simp [add_comm]
  have miss (eq : 2 * C + L + 2*T = M + 2) (few : X + T ≤ 1) (e : O = 0) :=
    exit eq few e k p
  have := W.toll_pos m
  omega

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/CellFaceOrder.lean
-- import hoisted: import PolygonDissection.CellOwnerWitness

open Set
namespace PolygonDissection.CellFaceOrder
open CellOwnerWitness GeometricSubdivision LocalPolygonGeometry
noncomputable section

/-- Recover the two actual endpoints from the closed cell and common
vertex set, without comparing affine coordinates of different raw edges. -/
theorem cell_vertices (V : Finset (ℝ × ℝ)) (a b : ℝ × ℝ) (s : Finset ℝ)
    (hs : ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ edgePoint a b t ∈ V)
    (c : ParamCell s) :
    cellSet a b c ∩ (V : Set (ℝ × ℝ)) =
      {edgePoint a b (lower c), edgePoint a b (upper c)} := by
  have hl := (hs (lower c)).mp c.val.1.property
  have hu := (hs (upper c)).mp c.val.2.property
  have hlu : lower c < upper c := c.property.1
  ext x
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,hV⟩
    rcases eq_or_lt_of_le ht.1 with he | hlt
    · rw [← he]
      simp
    rcases eq_or_lt_of_le ht.2 with he | hlt'
    · rw [he]
      simp
    exact False.elim (c.property.2 t
      ((hs t).mpr ⟨le_trans hl.1 ht.1,le_trans ht.2 hu.2.1,hV⟩) ⟨hlt,hlt'⟩)
  · intro hx
    rcases Set.mem_insert_iff.mp hx with he | he
    · rw [he]
      exact ⟨⟨lower c,⟨le_refl _,hlu.le⟩,rfl⟩,hl.2.2⟩
    · rw [Set.mem_singleton_iff.mp he]
      exact ⟨⟨upper c,⟨hlu.le,le_refl _⟩,rfl⟩,hu.2.2⟩

/-- Every member strictly below the last parameter determines a cell. -/
theorem exists_lower (s : Finset ℝ) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (t : ℝ) (ht : t ∈ s) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ c : ParamCell s, lower c = t := by
  obtain ⟨u,hu,w,hw,hut,htw,huw,hgap⟩ :=
    exists_consecutive_cell s h0 h1 t ht0 ht1
  have he : u = t := by
    rcases eq_or_lt_of_le hut with he | hlt
    · exact he
    · exact False.elim (hgap t ht ⟨hlt,htw⟩)
  exact ⟨⟨(⟨u,hu⟩,⟨w,hw⟩),huw,hgap⟩,he⟩

/-- The upper parameter also determines the cell. -/
theorem upper_injective (s : Finset ℝ) :
    Function.Injective (upper : ParamCell s → ℝ) := by
  intro c d h
  have he : lower c = lower d := by
    rcases lt_trichotomy (lower c) (lower d) with hcd | he | hdc
    · apply False.elim
      apply c.property.2 (lower d) d.val.1.property
      refine ⟨hcd,?_⟩
      change lower d < upper c
      rw [h]
      exact d.property.1
    · exact he
    · apply False.elim
      apply d.property.2 (lower c) c.val.1.property
      refine ⟨hdc,?_⟩
      change lower c < upper d
      rw [← h]
      exact c.property.1
  exact lower_injective s he

abbrev FaceCell {n : ℕ} (s : Fin n → Finset ℝ) :=
  Σ k : Fin n, ParamCell (s k)

def startKey {n : ℕ} {s : Fin n → Finset ℝ} (d : FaceCell s) : Fin n × ℝ :=
  (d.1, lower d.2)

/-- Only the terminal raw parameter is identified with the next raw
edge's initial parameter. No geometric vertex quotient is required. -/
def endKey {n : ℕ} {s : Fin n → Finset ℝ} (d : FaceCell s) : Fin n × ℝ :=
  if upper d.2 = 1 then (ProblemStatement.next d.1, 0)
  else (d.1, upper d.2)

theorem startKey_injective {n : ℕ} (s : Fin n → Finset ℝ) :
    Function.Injective (startKey : FaceCell s → Fin n × ℝ) := by
  rintro ⟨k,c⟩ ⟨l,d⟩ h
  have hkl : k = l := congrArg Prod.fst h
  subst l
  have hcd : c = d := lower_injective (s k) (congrArg Prod.snd h)
  subst d
  rfl

theorem endKey_injective {n : ℕ} (s : Fin n → Finset ℝ)
    (hbound : ∀ k t, t ∈ s k → 0 ≤ t ∧ t ≤ 1) :
    Function.Injective (endKey : FaceCell s → Fin n × ℝ) := by
  rintro ⟨k,c⟩ ⟨l,d⟩ h
  have hcpos : 0 < upper c :=
    lt_of_le_of_lt (hbound k _ c.val.1.property).1 c.property.1
  have hdpos : 0 < upper d :=
    lt_of_le_of_lt (hbound l _ d.val.1.property).1 d.property.1
  by_cases hc : upper c = 1 <;> by_cases hd : upper d = 1
  · have hkl : ProblemStatement.next k = ProblemStatement.next l := by
      simpa only [endKey, hc, hd, if_true] using congrArg Prod.fst h
    have hkl' : k = l := (finRotate n).injective (by
      rw [SimplePolygonLocal.rotate_eq_next, SimplePolygonLocal.rotate_eq_next]
      exact hkl)
    subst l
    have hcd : c = d := upper_injective (s k) (hc.trans hd.symm)
    subst d
    rfl
  · have hz : (0 : ℝ) = upper d := by
      simpa only [endKey, hc, hd, if_true, if_false] using congrArg Prod.snd h
    exact False.elim ((ne_of_gt hdpos) hz.symm)
  · have hz : upper c = (0 : ℝ) := by
      simpa only [endKey, hc, hd, if_true, if_false] using congrArg Prod.snd h
    exact False.elim ((ne_of_gt hcpos) hz)
  · have hkl : k = l := by
      simpa only [endKey, hc, hd, if_false] using congrArg Prod.fst h
    subst l
    have huv : upper c = upper d := by
      simpa only [endKey, hc, hd, if_false] using congrArg Prod.snd h
    have hcd : c = d := upper_injective (s k) huv
    subst d
    rfl

/-- The end key has exactly one following start key. On a finite type,
injectivity of end keys then supplies a permutation, with no predecessor
search or separate sorted-list construction. Single-cycle reachability
is a further assertion, not assumed here. -/
theorem face_successor {n : ℕ} (s : Fin n → Finset ℝ)
    (h0 : ∀ k, 0 ∈ s k) (h1 : ∀ k, 1 ∈ s k)
    (hbound : ∀ k t, t ∈ s k → 0 ≤ t ∧ t ≤ 1) :
    ∃ f : FaceCell s ≃ FaceCell s,
      ∀ d, startKey (f d) = endKey d := by
  classical
  have hnext (d : FaceCell s) : ∃ e : FaceCell s, startKey e = endKey d := by
    rcases d with ⟨k,c⟩
    by_cases hu : upper c = 1
    · let l := ProblemStatement.next k
      obtain ⟨e,he⟩ := exists_lower (s l) (h0 l) (h1 l) 0 (h0 l)
        (le_refl 0) zero_lt_one
      refine ⟨⟨l,e⟩,?_⟩
      simp only [startKey,endKey,hu,if_true,he,l]
    · have ht := hbound k (upper c) c.val.2.property
      obtain ⟨e,he⟩ := exists_lower (s k) (h0 k) (h1 k) (upper c)
        c.val.2.property ht.1 (lt_of_le_of_ne ht.2 hu)
      refine ⟨⟨k,e⟩,?_⟩
      simp only [startKey,endKey,hu,if_false,he]
  choose f hf using hnext
  have hinj : Function.Injective f := by
    intro a b h
    apply endKey_injective s hbound
    rw [← hf a,← hf b,h]
  haveI : Finite (FaceCell s) := by
    dsimp [FaceCell]
    infer_instance
  exact ⟨Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩,hf⟩


/-- A nonempty forward-closed set of raw edge indices is the whole
index set. Only the explicit modulo successor is used. -/
theorem raw_closed_all {n : ℕ} (P : Fin n → Prop)
    (seed : Fin n) (hseed : P seed)
    (hstep : ∀ k, P k → P (ProblemStatement.next k)) :
    ∀ k, P k := by
  classical
  let T := Finset.univ.filter P
  have hT : T.Nonempty := ⟨seed,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hseed⟩⟩
  let k := T.max' hT
  have hk : P k := (Finset.mem_filter.mp (Finset.max'_mem T hT)).2
  have hlast : k.val + 1 = n := by
    by_contra h
    have hklt := k.isLt
    have hlt : k.val + 1 < n := by omega
    have hnext : (ProblemStatement.next k).val = k.val + 1 :=
      Nat.mod_eq_of_lt hlt
    have hm : ProblemStatement.next k ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hstep k hk⟩
    have hle : (ProblemStatement.next k).val ≤ k.val :=
      Finset.le_max' T _ hm
    omega
  have hn : 0 < n := Nat.zero_lt_of_lt seed.isLt
  have hzero : (ProblemStatement.next k).val = 0 := by
    change (k.val + 1) % n = 0
    rw [hlast,Nat.mod_self]
  have hbase : ∀ h : 0 < n, P ⟨0,h⟩ := by
    intro h
    have he : ProblemStatement.next k = (⟨0,h⟩ : Fin n) := Fin.ext hzero
    rw [← he]
    exact hstep k hk
  have hall (j : ℕ) : ∀ h : j < n, P ⟨j,h⟩ := by
    induction j with
    | zero => exact hbase
    | succ j ih =>
      intro h
      have hj : j < n := by omega
      have he : ProblemStatement.next (⟨j,hj⟩ : Fin n) = ⟨j+1,h⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt h
      rw [← he]
      exact hstep ⟨j,hj⟩ (ih hj)
  intro j
  exact hall j.val j.isLt

/-- A reached cell in one raw edge forces the initial cell of the
next raw edge to be reached: take the maximum reached lower parameter. -/
theorem face_advance {n : ℕ} (s : Fin n → Finset ℝ)
    (f : FaceCell s → FaceCell s)
    (hf : ∀ d, startKey (f d) = endKey d)
    (P : FaceCell s → Prop) (hstep : ∀ d, P d → P (f d))
    (k : Fin n) (hk : ∃ d : FaceCell s, d.1 = k ∧ P d) :
    ∃ d : FaceCell s, startKey d = (ProblemStatement.next k,0) ∧ P d := by
  classical
  letI : Fintype (FaceCell s) := Fintype.ofFinite _
  let T := (Finset.univ.filter (fun d : FaceCell s => d.1 = k ∧ P d)).image
    (fun d => lower d.2)
  obtain ⟨a,ha,hPa⟩ := hk
  have hT : T.Nonempty :=
    ⟨lower a.2,Finset.mem_image.mpr
      ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hPa⟩,rfl⟩⟩
  obtain ⟨d,hd,he⟩ := Finset.mem_image.mp (Finset.max'_mem T hT)
  obtain ⟨hdk,hPd⟩ := (Finset.mem_filter.mp hd).2
  have hu : upper d.2 = 1 := by
    by_contra hu
    have hkey : startKey (f d) = (k,upper d.2) := by
      simpa only [endKey,hu,if_false,hdk] using hf d
    have hfk : (f d).1 = k := congrArg Prod.fst hkey
    have hfl : lower (f d).2 = upper d.2 := congrArg Prod.snd hkey
    have hm : lower (f d).2 ∈ T := Finset.mem_image.mpr
      ⟨f d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfk,hstep d hPd⟩,rfl⟩
    have hle := Finset.le_max' T _ hm
    rw [← he,hfl] at hle
    exact (not_lt_of_ge hle) d.2.property.1
  refine ⟨f d,?_,hstep d hPd⟩
  simpa only [endKey,hu,if_true,hdk] using hf d

/-- The successor has no proper nonempty forward-closed subset.
This proves single-cycle reachability without constructing an ordered
list, an orbit enumeration, or a first-return function. -/
theorem face_closed_all {n : ℕ} (s : Fin n → Finset ℝ)
    (hbound : ∀ k t, t ∈ s k → 0 ≤ t ∧ t ≤ 1)
    (f : FaceCell s → FaceCell s)
    (hf : ∀ d, startKey (f d) = endKey d)
    (P : FaceCell s → Prop) (seed : FaceCell s) (hseed : P seed)
    (hstep : ∀ d, P d → P (f d)) :
    ∀ e, P e := by
  classical
  letI : Fintype (FaceCell s) := Fintype.ofFinite _
  have hraw : ∀ k : Fin n, ∃ d : FaceCell s, d.1 = k ∧ P d := by
    apply raw_closed_all (fun k => ∃ d : FaceCell s, d.1 = k ∧ P d)
      seed.1 ⟨seed,rfl,hseed⟩
    intro k hk
    obtain ⟨d,hd,hPd⟩ := face_advance s f hf P hstep k hk
    exact ⟨d,congrArg Prod.fst hd,hPd⟩
  have hfirst (k : Fin n) : ∃ d : FaceCell s, startKey d = (k,0) ∧ P d := by
    let l := (finRotate n).symm k
    have hl : ProblemStatement.next l = k := by
      rw [← SimplePolygonLocal.rotate_eq_next]
      exact (finRotate n).apply_symm_apply k
    obtain ⟨d,hd,hPd⟩ := face_advance s f hf P hstep l (hraw l)
    exact ⟨d,by simpa only [hl] using hd,hPd⟩
  intro e
  obtain ⟨a,ha,hPa⟩ := hfirst e.1
  have he0 := (hbound e.1 _ e.2.val.1.property).1
  by_cases hez : lower e.2 = 0
  · have hkey : startKey a = startKey e := by
      simpa only [startKey,hez] using ha
    exact (startKey_injective s hkey) ▸ hPa
  have hepos : 0 < lower e.2 := lt_of_le_of_ne he0 (Ne.symm hez)
  have helt : lower e.2 < 1 :=
    lt_of_lt_of_le e.2.property.1 (hbound e.1 _ e.2.val.2.property).2
  let T := (Finset.univ.filter (fun d : FaceCell s =>
    d.1 = e.1 ∧ P d ∧ lower d.2 < lower e.2)).image (fun d => lower d.2)
  have hak : a.1 = e.1 := congrArg Prod.fst ha
  have hal : lower a.2 = 0 := congrArg Prod.snd ha
  have hT : T.Nonempty := ⟨lower a.2,Finset.mem_image.mpr
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hak,hPa,by rw [hal]; exact hepos⟩,rfl⟩⟩
  obtain ⟨d,hd,he⟩ := Finset.mem_image.mp (Finset.max'_mem T hT)
  obtain ⟨hdk,hPd,hdlt⟩ := (Finset.mem_filter.mp hd).2
  have hupper : upper d.2 ≤ lower e.2 := by
    by_contra hn
    have hm : lower e.2 ∈ s d.1 := by
      rw [hdk]
      exact e.2.val.1.property
    exact d.2.property.2 _ hm ⟨hdlt,lt_of_not_ge hn⟩
  have hu : upper d.2 ≠ 1 := ne_of_lt (lt_of_le_of_lt hupper helt)
  have hkey : startKey (f d) = (e.1,upper d.2) := by
    simpa only [endKey,hu,if_false,hdk] using hf d
  have hfk : (f d).1 = e.1 := congrArg Prod.fst hkey
  have hfl : lower (f d).2 = upper d.2 := congrArg Prod.snd hkey
  rcases eq_or_lt_of_le hupper with heq | hlt
  · have hh : startKey (f d) = startKey e := by
      simpa only [startKey,heq] using hkey
    exact (startKey_injective s hh) ▸ hstep d hPd
  · have hm : lower (f d).2 ∈ T := Finset.mem_image.mpr
      ⟨f d,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hfk,hstep d hPd,by rw [hfl]; exact hlt⟩,rfl⟩
    have hle := Finset.le_max' T _ hm
    rw [← he,hfl] at hle
    exact False.elim ((not_lt_of_ge hle) d.2.property.1)

/-- Explicit orbit consequence of the forward-closed-set argument. -/
theorem face_iterate_reaches {n : ℕ} (s : Fin n → Finset ℝ)
    (hbound : ∀ k t, t ∈ s k → 0 ≤ t ∧ t ≤ 1)
    (f : FaceCell s → FaceCell s)
    (hf : ∀ d, startKey (f d) = endKey d)
    (a b : FaceCell s) : ∃ m : ℕ, (f^[m]) a = b := by
  apply face_closed_all s hbound f hf (fun d => ∃ m : ℕ, (f^[m]) a = d)
    a ⟨0,rfl⟩
  rintro d ⟨m,hm⟩
  exact ⟨m+1,by rw [Function.iterate_succ_apply',hm]⟩

def keyPoint {n : ℕ} (v : Fin n → ℝ × ℝ) (k : Fin n × ℝ) : ℝ × ℝ :=
  edgePoint (v k.1) (v (ProblemStatement.next k.1)) k.2

def startPoint {n : ℕ} (v : Fin n → ℝ × ℝ)
    {s : Fin n → Finset ℝ} (d : FaceCell s) : ℝ × ℝ :=
  keyPoint v (startKey d)

def endPoint {n : ℕ} (v : Fin n → ℝ × ℝ)
    {s : Fin n → Finset ℝ} (d : FaceCell s) : ℝ × ℝ :=
  edgePoint (v d.1) (v (ProblemStatement.next d.1)) (upper d.2)

theorem endKey_point {n : ℕ} (v : Fin n → ℝ × ℝ)
    {s : Fin n → Finset ℝ} (d : FaceCell s) :
    keyPoint v (endKey d) = endPoint v d := by
  by_cases hu : upper d.2 = 1
  · simp [keyPoint,endKey,endPoint,hu,edgePoint] <;> ring
  · simp [keyPoint,endKey,endPoint,hu]

theorem face_successor_endpoint {n : ℕ} (v : Fin n → ℝ × ℝ)
    {s : Fin n → Finset ℝ} (f : FaceCell s → FaceCell s)
    (hf : ∀ d, startKey (f d) = endKey d) (d : FaceCell s) :
    startPoint v (f d) = endPoint v d := by
  rw [startPoint,hf d,endKey_point]


/-- Each geometric vertex occurs as a start point only once within a
face. An endpoint at raw parameter 1 is represented by the next raw
edge, not by the current raw edge. -/
theorem startPoint_injective {n : ℕ} (v : Fin n → ℝ × ℝ)
    (hn : 3 ≤ n) (hv : Function.Injective v)
    (hs : ∀ k l, k ≠ l → ∀ x ∈ ProblemStatement.edge v k ∩ ProblemStatement.edge v l,
      (x = v k ∨ x = v (ProblemStatement.next k)) ∧
      (x = v l ∨ x = v (ProblemStatement.next l)))
    (s : Fin n → Finset ℝ)
    (hbound : ∀ k t, t ∈ s k → 0 ≤ t ∧ t ≤ 1) :
    Function.Injective (startPoint v : FaceCell s → ℝ × ℝ) := by
  have hneq (k : Fin n) : v k ≠ v (ProblemStatement.next k) := by
    intro h
    exact SimplePolygonLocal.next_ne_self hn k ((hv h).symm)
  have hlt (d : FaceCell s) : lower d.2 < 1 :=
    lt_of_lt_of_le d.2.property.1 (hbound d.1 _ d.2.val.2.property).2
  have hraw (d : FaceCell s) : startPoint v d ∈ ProblemStatement.edge v d.1 := by
    rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment]
    exact ⟨lower d.2,⟨(hbound d.1 _ d.2.val.1.property).1,(hlt d).le⟩,rfl⟩
  have hnotlast (d : FaceCell s) : startPoint v d ≠ v (ProblemStatement.next d.1) := by
    intro h
    have he : edgePoint (v d.1) (v (ProblemStatement.next d.1)) (lower d.2) =
        edgePoint (v d.1) (v (ProblemStatement.next d.1)) 1 := by
      change startPoint v d = _
      rw [h]
      simp [edgePoint] <;> ring
    exact (ne_of_lt (hlt d)) (edgePoint_injective _ _ (hneq d.1) he)
  intro d e h
  have hde : d.1 = e.1 := by
    by_contra hn'
    obtain ⟨hd,he⟩ := hs d.1 e.1 hn' (startPoint v d)
      ⟨hraw d,h.symm ▸ hraw e⟩
    have hds : startPoint v d = v d.1 := hd.resolve_right (hnotlast d)
    have hes : startPoint v d = v e.1 :=
      he.resolve_right (fun he' => hnotlast e (h.symm.trans he'))
    exact hn' (hv (hds.symm.trans hes))
  rcases d with ⟨k,c⟩
  rcases e with ⟨l,d⟩
  change k = l at hde
  subst l
  have hcd : lower c = lower d := edgePoint_injective _ _ (hneq k) h
  exact startKey_injective s (Prod.ext rfl hcd)

/-- Equal closed cell occurrences have equal unordered endpoint sets,
using their shared raw vertex set rather than any affine transport. -/
theorem occurrence_endpoint_pair {I : Type*} {n : I → ℕ}
    (v : ∀ i, Fin (n i) → ℝ × ℝ) (s : ∀ i, Fin (n i) → Finset ℝ)
    (V : Finset (ℝ × ℝ))
    (hs : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (d e : Occurrence n s) (he : occurrenceSet v s d = occurrenceSet v s e) :
    ({startPoint (v d.1) d.2,endPoint (v d.1) d.2} : Set (ℝ × ℝ)) =
      {startPoint (v e.1) e.2,endPoint (v e.1) e.2} := by
  have h := congrArg (fun C : Set (ℝ × ℝ) => C ∩ (V : Set (ℝ × ℝ))) he
  change cellSet (v d.1 d.2.1) (v d.1 (ProblemStatement.next d.2.1)) d.2.2 ∩
      (V : Set (ℝ × ℝ)) =
    cellSet (v e.1 e.2.1) (v e.1 (ProblemStatement.next e.2.1)) e.2.2 ∩
      (V : Set (ℝ × ℝ)) at h
  rw [cell_vertices V _ _ _ (hs d.1 d.2.1) d.2.2,
    cell_vertices V _ _ _ (hs e.1 e.2.1) e.2.2] at h
  exact h

theorem endpoints_same_or_swapped {X : Type*} (a b c d : X)
    (hab : a ≠ b) (h : ({a,b} : Set X) = {c,d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c,d} : Set X) := h ▸ (by simp : a ∈ ({a,b} : Set X))
  have hb : b ∈ ({c,d} : Set X) := h ▸ (by simp : b ∈ ({a,b} : Set X))
  have ha' : a = c ∨ a = d := by simpa using ha
  have hb' : b = c ∨ b = d := by simpa using hb
  rcases ha' with hac | had
  · exact Or.inl ⟨hac,hb'.resolve_left (fun hbc => hab (hac.trans hbc.symm))⟩
  · exact Or.inr ⟨had,hb'.resolve_right (fun hbd => hab (had.trans hbd.symm))⟩

end
end PolygonDissection.CellFaceOrder
end

section
-- Source: PolygonDissection/Research/CornerDeletion/CornerBudget.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.CornerDeletion.Shares
-- import hoisted: import Mathlib.Algebra.BigOperators.Field

/-! # Corner budget for a regular pair

Without row or boundary data one can already bound the Euler characteristic
by counting components carrying corners. Noncorner leaves must be excluded
for this step, but not for vertex deletion. -/

namespace PolygonDissection.Research.CornerDeletion
open LeafTreeSupport LeafComponentRestriction LeafVDComponent
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable {u v : E → V} {P Q : Finset V} {w : E → ℝ} {turn : V → ℝ} {side : V → Bool}
variable {m n : ℕ} {a b : ℝ}

omit [DecidableEq V] in
/-- An incidence sum of one or two cannot be carried by a single
true angle. No bipartition or positivity is needed for this fact. -/
theorem degree_of_straight_or_full (u v : E → V) (w : E → ℝ)
    (trueAngle : ∀ e, w e ≠ 1 ∧ w e ≠ 2) (x : V)
    (other : angleSum u v w x = 1 ∨ angleSum u v w x = 2) :
    2 ≤ degree u v x := by
  obtain ⟨e,he⟩ : ∃ e, incident u v x e := by
    by_contra! empty
    have zero : angleSum u v w x = 0 := by simp [angleSum,empty]
    rcases other with eq|eq <;> linarith
  have pos := degree_pos u v he
  by_contra! small
  have one : degree u v x = 1 := by omega
  have eq : angleSum u v w x = w e := by
    unfold angleSum
    rw [Finset.sum_eq_single e,if_pos he]
    · intro j _ ne
      exact if_neg fun hj => ne (degree_one_unique u v one hj he)
    · simp
  rw [eq] at other
  exact other.elim (trueAngle e).1 (trueAngle e).2

omit [DecidableEq V] in
theorem BipartiteAngles.ordinary_degree (h : BipartiteAngles u v w side P Q turn)
    (trueAngle : ∀ e, w e ≠ 1 ∧ w e ≠ 2) (x : V) (hp : x ∉ P) (hq : x ∉ Q) :
    2 ≤ degree u v x :=
  degree_of_straight_or_full u v w trueAngle x (h.other x hp hq)

theorem chi_nonpos_of_min_degree (u v : E → V) (r : V)
    (minDegree : ∀ x ∈ component u v r, 2 ≤ degree u v x) :
    chi u (component u v r) ≤ 0 := by
  have total := LeafComponentBalance.degree_excess_sum (src u v r) (dst u v r)
  have nonneg : 0 ≤ 2*(Fintype.card (CE u v r) : ℤ) - 2*(Fintype.card (CV u v r) : ℤ) := by
    rw [←total]
    apply Finset.sum_nonneg
    intro x _
    rw [degree_restrict]
    have hx := minDegree x.val ((mem_component ..).mpr x.property)
    omega
  rw [← euler_onComponent,euler]
  omega

omit [Fintype E] in
theorem sum_card_components (u v : E → V) (P : Finset V) :
    ∑ C ∈ components u v Finset.univ, (C ∩ P).card = P.card := by
  have sum := sum_components u v Finset.univ (fun _ => Finset.mem_univ _)
    (fun _ => Finset.mem_univ _) (fun x => if x ∈ P then 1 else (0 : ℕ))
  simpa only [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_id] using sum

/-- Bounds the Euler characteristic component by component, including
the surplus on mixed components. A corner-free component costs nothing. -/
theorem CornerBalance.chi_share (h : CornerBalance u v P Q w turn)
    (hp : ∀ x ∈ P, turn x = 2 / (m : ℝ)) (hq : ∀ x ∈ Q, turn x = 2 / (n : ℝ))
    (hm : 0 < m) (hn : 0 < n) (d : ∀ x ∉ P, x ∉ Q → 2 ≤ degree u v x)
    (ha : (m.gcd 2 : ℝ) ≤ a) (hb : (n.gcd 2 : ℝ) ≤ b) (r : V) :
    let C := component u v r
    let x := ((C ∩ P).card : ℝ) / m
    let y := ((C ∩ Q).card : ℝ) / n
    (chi u C : ℝ) + (a + b - m.gcd n) * min x y ≤ a * x + b * y := by
  let C := component u v r
  let x := ((C ∩ P).card : ℝ) / m
  let y := ((C ∩ Q).card : ℝ) / n
  change (chi u C : ℝ) + (a + b - m.gcd n) * min x y ≤ a * x + b * y
  have mpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have mx : (m : ℝ) * x = (C ∩ P).card := mul_div_cancel₀ _ mpos.ne'
  have ny : (n : ℝ) * y = (C ∩ Q).card := mul_div_cancel₀ _ npos.ne'
  by_cases pos : 0 < x + y
  · have turnDiff : ∃ z : ℤ, 2 * x - 2 * y = (z : ℝ) := by
      obtain ⟨z,hz⟩ := h.component_turn r
      rw [sum_regular_turn (C ∩ P) (fun i hi => hp i (Finset.mem_inter.mp hi).2),
        sum_regular_turn (C ∩ Q) (fun i hi => hq i (Finset.mem_inter.mp hi).2),
        mul_div_assoc,mul_div_assoc] at hz
      exact ⟨z,hz⟩
    have cost := share_bound hm hn hx hy pos
      ⟨(C ∩ P).card,by push_cast; exact mx⟩ ⟨(C ∩ Q).card,by push_cast; exact ny⟩ turnDiff ha hb
    have le : (chi u C : ℝ) ≤ 1 := by
      unfold C
      rw [chi_component]; push_cast; simp
    exact (add_le_add_left le _).trans cost
  · have xp : x = 0 := by linarith
    have yq : y = 0 := by linarith
    rw [xp,mul_zero] at mx
    rw [yq,mul_zero] at ny
    have emptyP : C ∩ P = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast mx.symm)
    have emptyQ : C ∩ Q = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast ny.symm)
    have le : chi u C ≤ 0 := by
      apply chi_nonpos_of_min_degree
      intro i hi
      apply d
      · intro hP
        exact Finset.notMem_empty i (emptyP ▸ (Finset.mem_inter.mpr ⟨hi,hP⟩ : i ∈ C ∩ P))
      · intro hQ
        exact Finset.notMem_empty i (emptyQ ▸ (Finset.mem_inter.mpr ⟨hi,hQ⟩ : i ∈ C ∩ Q))
    simp [xp,yq,le]

/-- Overlap of the two corner distributions on the set of components.
With m and n equal to the two totals this is one minus their total
variation distance. -/
def overlap (u v : E → V) (P Q : Finset V) (m n : ℕ) : ℝ :=
  ∑ C ∈ components u v Finset.univ,
    min ((C ∩ P).card / (m : ℝ)) ((C ∩ Q).card / (n : ℝ))

omit [Fintype E] in
theorem sum_shares (u v : E → V) (P : Finset V) (hm : 0 < m) (pm : P.card = m) :
    ∑ C ∈ components u v Finset.univ, (C ∩ P).card / (m : ℝ) = 1 := by
  rw [← Finset.sum_div,← Nat.cast_sum,sum_card_components,pm,div_self (by positivity)]

omit [Fintype E] in
theorem overlap_bounds (u v : E → V) (P Q : Finset V) (hm : 0 < m) (pm : P.card = m) (n : ℕ) :
    0 ≤ overlap u v P Q m n ∧ overlap u v P Q m n ≤ 1 := by
  exact ⟨Finset.sum_nonneg (fun _ _ => le_min (by positivity) (by positivity)),
    (Finset.sum_le_sum (fun _ _ => min_le_left _ _)).trans_eq (sum_shares u v P hm pm)⟩

omit [Fintype E] in
theorem overlap_zero_iff (u v : E → V) (P Q : Finset V) (hm : 0 < m) (hn : 0 < n) :
    overlap u v P Q m n = 0 ↔
      ∀ r, (component u v r ∩ P).card = 0 ∨ (component u v r ∩ Q).card = 0 := by
  have nonneg (C : Finset V) (_ : C ∈ components u v Finset.univ) :
      0 ≤ min ((C ∩ P).card / (m : ℝ)) ((C ∩ Q).card / (n : ℝ)) :=
    le_min (by positivity) (by positivity)
  rw [overlap,Finset.sum_eq_zero_iff_of_nonneg nonneg]
  constructor
  · intro h r
    have eq := h _ (Finset.mem_image_of_mem (component u v) (Finset.mem_univ r))
    by_contra! both
    have pos : 0 < min ((component u v r ∩ P).card / (m : ℝ))
        ((component u v r ∩ Q).card / (n : ℝ)) := by
      obtain ⟨p,q⟩ := both
      exact lt_min (by positivity) (by positivity)
    exact pos.ne' eq
  · intro h C hc
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hc
    rcases h r with e|e
    · simp only [e,Nat.cast_zero,zero_div]
      exact min_eq_left (by positivity)
    · simp only [e,Nat.cast_zero,zero_div]
      exact min_eq_right (by positivity)

omit [Fintype E] in
theorem overlap_one_iff (u v : E → V) (P Q : Finset V)
    (hm : 0 < m) (hn : 0 < n) (pm : P.card = m) (qn : Q.card = n) :
    overlap u v P Q m n = 1 ↔
      ∀ r, (component u v r ∩ P).card / (m : ℝ) = (component u v r ∩ Q).card / (n : ℝ) := by
  let X := fun C : Finset V => (C ∩ P).card / (m : ℝ)
  let Y := fun C : Finset V => (C ∩ Q).card / (n : ℝ)
  have left (C) (_ : C ∈ components u v Finset.univ) : min (X C) (Y C) ≤ X C := min_le_left _ _
  have right (C) (_ : C ∈ components u v Finset.univ) : min (X C) (Y C) ≤ Y C := min_le_right _ _
  constructor
  · intro eq r
    have p := (Finset.sum_eq_sum_iff_of_le left).mp (eq.trans (sum_shares u v P hm pm).symm)
    have q := (Finset.sum_eq_sum_iff_of_le right).mp (eq.trans (sum_shares u v Q hn qn).symm)
    have hr := Finset.mem_image_of_mem (component u v) (Finset.mem_univ r)
    exact (p _ hr).symm.trans (q _ hr)
  · intro h
    refine Eq.trans ?_ (sum_shares u v P hm pm)
    apply Finset.sum_congr rfl
    intro C hc
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hc
    exact min_eq_left (h r).le

section Budget

variable (h : CornerBalance u v P Q w turn)
variable (hp : ∀ x ∈ P, turn x = 2 / (m : ℝ)) (hq : ∀ x ∈ Q, turn x = 2 / (n : ℝ))
variable (hm : 0 < m) (hn : 0 < n) (pm : P.card = m) (qn : Q.card = n)
variable (d : ∀ x ∉ P, x ∉ Q → 2 ≤ degree u v x)
include h hp hq hm hn pm qn d

/-- Interpolate between the pure and proportional budgets using the
actual vertex components. This works in either order of the budgets. -/
theorem CornerBalance.euler_interpolation :
    (euler V E : ℝ) ≤ (1 - overlap u v P Q m n) * ↑(m.gcd 2 + n.gcd 2) +
      overlap u v P Q m n * m.gcd n := by
  let a : ℝ := m.gcd 2
  let b : ℝ := n.gcd 2
  have cost (C) (hC : C ∈ components u v Finset.univ) :
      (chi u C : ℝ) + (a + b - m.gcd n) *
        min ((C ∩ P).card / (m : ℝ)) ((C ∩ Q).card / (n : ℝ)) ≤
        a * ((C ∩ P).card / (m : ℝ)) + b * ((C ∩ Q).card / (n : ℝ)) := by
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hC
    exact h.chi_share hp hq hm hn d (le_refl a) (le_refl b) r
  have bound := Finset.sum_le_sum cost
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Int.cast_sum,
    sum_chi u v _ (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _),
    Finset.card_univ,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    sum_shares u v P hm pm,sum_shares u v Q hn qn] at bound
  unfold a b at bound
  unfold overlap euler
  rw [Nat.cast_add]
  linarith

theorem CornerBalance.euler_le_gcd :
    euler V E ≤ (max (m.gcd n) (m.gcd 2 + n.gcd 2) : ℕ) := by
  have budget := h.euler_interpolation hp hq hm hn pm qn d
  obtain ⟨lo,hi⟩ := overlap_bounds u v P Q hm pm n
  let K : ℝ := ↑(max (m.gcd n) (m.gcd 2 + n.gcd 2))
  have left : (↑(m.gcd 2 + n.gcd 2) : ℝ) ≤ K := Nat.cast_le.mpr (le_max_right _ _)
  have right : (m.gcd n : ℝ) ≤ K := Nat.cast_le.mpr (le_max_left _ _)
  have le : (euler V E : ℝ) ≤ K := by
    linarith [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hi),mul_le_mul_of_nonneg_left right lo]
  unfold K at le
  exact_mod_cast le

/-- Necessary equality conditions. When the budgets coincide the
interpolation alone does not force either extreme. -/
theorem CornerBalance.euler_extremal
    (eq : euler V E = (max (m.gcd n) (m.gcd 2 + n.gcd 2) : ℕ)) :
    (m.gcd n < m.gcd 2 + n.gcd 2 →
      ∀ r, (component u v r ∩ P).card = 0 ∨ (component u v r ∩ Q).card = 0) ∧
    (m.gcd 2 + n.gcd 2 < m.gcd n →
      ∀ r, (component u v r ∩ P).card / (m : ℝ) = (component u v r ∩ Q).card / (n : ℝ)) := by
  have budget := h.euler_interpolation hp hq hm hn pm qn d
  obtain ⟨lo,hi⟩ := overlap_bounds u v P Q hm pm n
  rw [eq,Int.cast_natCast] at budget
  constructor
  · intro lt
    apply (overlap_zero_iff u v P Q hm hn).mp
    rw [max_eq_right lt.le] at budget
    have gap : (m.gcd n : ℝ) < ↑(m.gcd 2 + n.gcd 2) := by exact_mod_cast lt
    by_contra ne
    linarith [mul_lt_mul_of_pos_left gap (lt_of_le_of_ne lo (Ne.symm ne))]
  · intro lt
    apply (overlap_one_iff u v P Q hm hn pm qn).mp
    rw [max_eq_left lt.le] at budget
    have gap : (↑(m.gcd 2 + n.gcd 2) : ℝ) < m.gcd n := by exact_mod_cast lt
    by_contra ne
    linarith [mul_lt_mul_of_pos_left gap (sub_pos.mpr (lt_of_le_of_ne hi ne))]

end Budget
end
end PolygonDissection.Research.CornerDeletion
end

section
-- Source: PolygonDissection/Research/RowGraph/PathCosts.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.ClassPartition
-- import hoisted: import PolygonDissection.Research.RowGraph.RowCost
-- import hoisted: import PolygonDissection.Research.RowGraph.BlockEstimate

/-! # Applying the sharp path costs at every connected block -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section


namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)
local notation "R" => Cycles W.next
local notation "F" => W.cut.Class
variable {α : ℝ} (o : W.Ordered α)

local notation "M" => W.tally WalkData.marks
local notation "X" => W.crossings
local notation "C" => W.loops.card
local notation "L" => (W.sides false + W.sides true)
local notation "T" => W.toll
local notation "Y" => (W.oddEnds false + W.oddEnds true)
local notation "O" => W.oddCycles

include o in
theorem internal_cost (i : I) (a : ¬ W.Meets false) (b : ¬ W.Meets true) : 2 ≤ M := by
  have no (j : I) : ¬W.gap j := by
    intro g
    have e : W.Meets (W.kind j) :=
      (W.meets_port _).mpr ⟨(j,true),(W.join_eq _).mpr g,rfl⟩
    cases h : W.kind j <;> rw [h] at e
    · exact a e
    exact b e
  obtain ⟨_,_,_,_,_,_,j,_,m⟩ := o.folds i (fun j _ => no j)
  have pos : 0 < M := by
    rw [tally,W.total_marks]
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_univ _,by rw [if_pos m];decide⟩
  have z := mt (W.sees o _).mpr a
  have t := mt (W.sees o _).mpr b
  have p := W.marks_mod o
  omega

include o in
theorem direct (irr : Irrational α) (conn : W.Connected) (i : I) : W.Bounds := by
  have x := (W.counted o false).1
  have inside := W.internal_cost o i
  have reserve := W.closed_price
  refine ⟨W.twice_sides o,x,W.sees o,W.marks_mod o,inside,?_,?_,?_⟩
  · intro loop
    have c := W.closed_count.1
    by_cases pos : W.Meets false ∨ W.Meets true
    · rcases pos with a|a <;> have := (W.loops_bound o conn a).1 <;> omega
    rw [W.sees o,W.sees o] at pos
    omega
  · unfold bill
    by_cases pos : W.Meets false ∨ W.Meets true
    · rcases pos with a|a <;> have := W.symmetric o conn irr a <;> omega
    obtain ⟨a,b⟩ := not_or.mp pos
    obtain ⟨ax,t⟩ := W.pure_count (fun c => a c.1)
    rw [ax,W.no_ends a,W.no_ends b,t]
    unfold circuits
    have am := inside a b
    have o' := W.odd_split
    have money := W.odd_le
    split
    · next p => have := W.odd_cycles_zero.mpr p.1; omega
    omega
  intro mix k
  have := W.side_cost o conn irr mix k
  omega

theorem cost_formula (b : W.Bounds) :
    W.tally WalkData.charge = 2 * (X + Y + O) := by
  have e : W.tally WalkData.charge = W.tally WalkData.crosses + 2 * W.tally WalkData.odd := by
    simp only [tally,WalkData.charge,sum_add_distrib,mul_sum]
  rw [e,b.cross,W.odd_split]
  omega

namespace Bounds
variable {W : Wiring I} (b : W.Bounds)
include b

/-- Under tight payment every clean shore is even. In the mixed
case both one-sided bounds must be tight simultaneously. -/
theorem even_of_clean {α : ℝ} (ordered : W.Ordered α) {k : Bool} (zero : W.Clean k) (none : W.EvenCycles)
    (eq : W.tally WalkData.charge = 2 * W.tally WalkData.marks) :
    4 ∣ W.tally (fun r => r.visits k) := by
  rw [b.ends]
  rw [W.cost_formula b] at eq
  have j := (W.odd_ends_zero _).mpr zero
  have o := W.odd_cycles_zero.mpr none
  have p := b.parity
  by_cases mix : W.Both
  · have i := b.shore mix false
    have h := b.shore mix true
    simp only [Bool.not_false,Bool.not_true] at i h
    have left := W.returns_le ordered false
    have right := W.returns_le ordered true
    cases k <;> omega
  have n := W.pure_count mix
  by_cases a : W.Meets k
  · have other : ¬W.Meets (!k) := by cases k <;> simp [Both,a] at mix ⊢ <;> exact mix
    have t := mt (b.rim _).mpr other
    have r := W.no_ends other
    cases k <;> simp only [Bool.not_false,Bool.not_true] at * <;> omega
  have := mt (b.rim _).mpr a
  omega

theorem payment :
    W.tally WalkData.charge + (if W.Both ∧ W.crossings = 0 then 4 else 0) +
      (if W.EvenCycles ∧ W.Loop then 4 else 0) ≤ 2 * W.tally WalkData.marks := by
  rw [W.cost_formula b]
  have t := b.bound
  unfold bill toll circuits at t
  split_ifs at * <;> omega

theorem pays {α : ℝ} (o : W.Ordered α) : W.Pays := by
  have t := b.payment
  refine ⟨by omega,?_,?_⟩
  · intro even loop
    rw [if_pos (show W.EvenCycles ∧ W.Loop from ⟨even,loop⟩)] at t
    omega
  intro zero
  exact b.even_of_clean o (fun i _ => zero i) (fun i _ => zero i)

end Bounds

theorem bounds_part (o : W.Ordered α) (irr : Irrational α) (b : W.Block) :
    (W.part b).Bounds :=
  (W.part b).direct (W.ordered_part b o) irr (W.connected_part b) (W.inhabited b).some

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/Weights.lean
-- import hoisted: import PolygonDissection.Research.CornerDeletion.Shares

/-! # Weights for the vertex side of the row inequality

The pure bound uses the mark parity supplied by a single shore. The
mixed bound is the earlier two-share Bézout lemma. -/
namespace PolygonDissection.Research.RowGraph
open Finset ReducedIncidence
open scoped Classical BigOperators
noncomputable section


def A (m : ℕ) := (m - 2).gcd 4
def W (m n : ℕ) := max (A m + A n) (m.gcd n)

theorem A_cases {m : ℕ} (hm : 3 ≤ m) :
    (m % 2 = 1 ∧ A m = 1 ∧ m.gcd 2 = 1) ∨
    (m % 4 = 0 ∧ A m = 2 ∧ m.gcd 2 = 2) ∨
    (m % 4 = 2 ∧ A m = 4 ∧ m.gcd 2 = 2) := by
  unfold A
  rw [Nat.gcd_comm (m-2),Nat.gcd_rec 4, Nat.gcd_comm m 2,Nat.gcd_rec 2 m]
  have cases : (m-2)%4 = 0 ∨ (m-2)%4 = 1 ∨ (m-2)%4 = 2 ∨ (m-2)%4 = 3 := by omega
  rcases cases with h|h|h|h
  · right; right; rw [h,show m%2=0 by omega]; exact ⟨by omega,by decide,by decide⟩
  · left; rw [h,show m%2=1 by omega]; exact ⟨rfl,by decide,by decide⟩
  · right; left; rw [h,show m%2=0 by omega]; exact ⟨by omega,by decide,by decide⟩
  · left; rw [h,show m%2=1 by omega]; exact ⟨rfl,by decide,by decide⟩

theorem gcd_two_le_A {m : ℕ} (hm : 3 ≤ m) : m.gcd 2 ≤ A m := by
  have := A_cases hm
  omega

/-- The only integral gap of size one compatible with an extremal
nondisk would require two odd hosts and slack in both pure weights. -/
theorem odd_budget {m n : ℕ} {k : ℤ} (hm : 3 ≤ m) (hn : 3 ≤ n) (w : W m n = m.gcd n)
    (one : 4*k - m - n - 4 + W m n = 1) :
    ¬ 2 ∣ m ∧ A m + A n < W m n := by
  have de : 2 ∣ m.gcd n ↔ 2 ∣ m ∧ 2 ∣ n := by
    exact ⟨fun h => ⟨dvd_trans h (Nat.gcd_dvd_left _ _),dvd_trans h (Nat.gcd_dvd_right _ _)⟩,
      fun h => Nat.dvd_gcd h.1 h.2⟩
  have maxed : A m + A n ≤ W m n := le_max_left _ _
  have ac := A_cases hm
  have bc := A_cases hn
  omega

theorem coefficients (m n : ℕ) :
    ∃ a b : ℝ, (A m : ℝ) ≤ a ∧ (A n : ℝ) ≤ b ∧ a + b = W m n ∧
    (A m + A n < W m n → (A m : ℝ) < a ∧ (A n : ℝ) < b) := by
  let t : ℝ := ((W m n : ℝ) - (A m + (A n : ℝ))) / 2
  have h : (A m : ℝ) + A n ≤ W m n := by
    exact_mod_cast (show A m + A n ≤ W m n from le_max_left _ _)
  refine ⟨A m + t, A n + t,?_,?_,?_,?_⟩
  · unfold t; linarith
  · unfold t; linarith
  · unfold t; ring
  · intro strict
    have lt : (A m : ℝ) + A n < W m n := by exact_mod_cast strict
    unfold t
    constructor <;> linarith

variable {m n r s : ℕ}

/-- A pure component carries either all or half of its shore. In the
small-weight cases its parity requires at least one odd segment. -/
theorem pure_cost (hm : 3 ≤ m) (hr : 0 < r) (le : r ≤ m) {z : ℤ}
    (eq : 2 * ((r : ℝ) / m) = z) {t : ℕ} (par : (r - z - t : ℤ) % 2 = 0)
    {a : ℝ} (ha : (A m : ℝ) ≤ a) :
    2 ≤ a * (r / (m : ℝ)) + t ∧
    ((A m : ℝ) < a → 2 < a * (r / (m : ℝ)) + t) := by
  have hm' : 0 < (m : ℝ) := by positivity
  have hpos : 0 < (r : ℝ) / m := by positivity
  have hle : (r : ℝ) / m ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast le)
  have zp : (0 : ℤ) < z := (Int.cast_pos (R := ℝ)).mp (by linarith)
  have zle : z ≤ 2 := by exact_mod_cast (show (z : ℝ) ≤ 2 by linarith)
  have base : 2 ≤ (A m : ℝ) * (r / (m : ℝ)) + t := by
    have ac := A_cases hm
    rcases (show z = 1 ∨ z = 2 by omega) with h|h
    · rw [h,Int.cast_one] at eq
      have half : 2 * r = m := by
        rw [← mul_div_assoc,div_eq_iff hm'.ne',one_mul] at eq
        exact_mod_cast eq
      have ar : 4 ≤ A m + 2*t := by omega
      have ar' : (4 : ℝ) ≤ A m + 2*(t : ℝ) := by exact_mod_cast ar
      rw [show (r : ℝ) / m = 1/2 by linarith]
      linarith
    · rw [h] at eq
      push_cast at eq
      have whole : r = m := by
        have one : (r : ℝ) / m = 1 := by linarith
        rw [div_eq_iff hm'.ne',one_mul] at one
        exact_mod_cast one
      have ar : 2 ≤ A m + t := by omega
      rw [show (r : ℝ) / m = 1 by linarith,mul_one]
      exact_mod_cast ar
  exact ⟨base.trans (add_le_add_left (mul_le_mul_of_nonneg_right ha hpos.le) _),
    fun gt => base.trans_lt (add_lt_add_left (mul_lt_mul_of_pos_right gt hpos) _)⟩

theorem mixed_cost (hm : 3 ≤ m) (hn : 3 ≤ n) (hr : 0 < r) (hs : 0 < s)
    {z : ℤ} (eq : 2 * (r / (m : ℝ)) - 2 * (s / (n : ℝ)) = z)
    {a b : ℝ} (ha : (A m : ℝ) ≤ a) (hb : (A n : ℝ) ≤ b)
    (sum : a + b = W m n) :
    1 ≤ a * (r / (m : ℝ)) + b * (s / (n : ℝ)) ∧
    (m.gcd n < W m n → 1 < a * (r / (m : ℝ)) + b * (s / (n : ℝ))) := by
  have pm : 0 < (m : ℝ) := by positivity
  have pn : 0 < (n : ℝ) := by positivity
  have pos : 0 < min (r / (m : ℝ)) (s / (n : ℝ)) := lt_min (by positivity) (by positivity)
  have cost := CornerDeletion.share_bound (m := m) (n := n)
    (x := (r : ℝ) / m) (y := (s : ℝ) / n) (a := a) (b := b)
    (by omega) (by omega) (by positivity) (by positivity) (by positivity)
    ⟨r,by push_cast; rw [mul_div_cancel₀ _ pm.ne']⟩
    ⟨s,by push_cast; rw [mul_div_cancel₀ _ pn.ne']⟩ ⟨z,eq⟩
    ((Nat.cast_le.mpr (gcd_two_le_A hm)).trans ha)
    ((Nat.cast_le.mpr (gcd_two_le_A hn)).trans hb)
  rw [sum] at cost
  have h : (m.gcd n : ℝ) ≤ W m n := Nat.cast_le.mpr (le_max_right _ _)
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) pos.le)).trans cost,
    fun gt => (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr gt)) pos)).trans_le cost⟩

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/CellOrientation.lean
-- import hoisted: import PolygonDissection.CellFaceOrder

open Set
namespace PolygonDissection.CellOrientation
open AffineSectorTransport LocalPolygonGeometry GeometricSubdivision
open RegularClosedFromSectors
noncomputable section

/-- The actual choice of interior side is forced by regular closedness.
This works for straight rectangles and the two sectors at a corner.
Neither a choice of orientation nor connectedness of the whole interior
is a hypothesis. -/
theorem two_side_choice {X : Type*} [TopologicalSpace X]
    (P U A B : Set X) (p : X) (hc : IsClosed P)
    (hreg : closure (interior P) = P)
    (hU : IsOpen U) (hpU : p ∈ U) (hp : p ∈ frontier P)
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hpartition : U \ frontier P = A ∪ B) :
    (A ⊆ interior P ∧ B ⊆ Pᶜ) ∨
      (B ⊆ interior P ∧ A ⊆ Pᶜ) := by
  have ha : A ⊆ U \ frontier P := by rw [hpartition]; exact subset_union_left
  have hb : B ⊆ U \ frontier P := by rw [hpartition]; exact subset_union_right
  have hda : Disjoint A (frontier P) :=
    Set.disjoint_left.mpr (fun x hx hf => (ha hx).2 hf)
  have hdb : Disjoint B (frontier P) :=
    Set.disjoint_left.mpr (fun x hx hf => (hb hx).2 hf)
  have hp' := hp
  rw [hc.frontier_eq] at hp'
  rcases side_dichotomy P A hc hA hda with hiA | hoA <;>
    rcases side_dichotomy P B hc hB hdb with hiB | hoB
  · exfalso
    apply hp'.2
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (hU.mem_nhds hpU)
    intro x hx
    by_cases hxf : x ∈ frontier P
    · rw [hc.frontier_eq] at hxf
      exact hxf.1
    · have hxs : x ∈ A ∪ B := hpartition ▸ (show x ∈ U \ frontier P from ⟨hx,hxf⟩)
      exact hxs.elim (fun h => interior_subset (hiA h)) (fun h => interior_subset (hiB h))
  · exact Or.inl ⟨hiA,hoB⟩
  · exact Or.inr ⟨hiB,hoA⟩
  · exfalso
    have hpcl : p ∈ closure (interior P) := hreg.symm ▸ hp'.1
    obtain ⟨x,hxU,hxI⟩ := mem_closure_iff.mp hpcl U hU hpU
    have hxf : x ∉ frontier P := by
      rw [hc.frontier_eq]
      exact fun h => h.2 hxI
    have hxs : x ∈ A ∪ B := hpartition ▸ (show x ∈ U \ frontier P from ⟨hxU,hxf⟩)
    exact hxs.elim (fun h => hoA h (interior_subset hxI))
      (fun h => hoB h (interior_subset hxI))

/-- In a straight normalized chart the interior is exactly one strict
half of the box. In particular this is stronger than local two-sidedness. -/
theorem straight_interior_choice (P : Set Plane) {r : ℝ} (hr : 0 < r)
    (hc : IsClosed P) (hreg : closure (interior P) = P)
    (hp : (0 : Plane) ∈ frontier P)
    (hchart : LocalSectors.box r ∩ frontier P =
      LocalSectors.box r ∩ {z : Plane | z.2 = 0}) :
    (∀ z ∈ LocalSectors.box r, z ∈ interior P ↔ 0 < z.2) ∨
    (∀ z ∈ LocalSectors.box r, z ∈ interior P ↔ z.2 < 0) := by
  let A := Noncrossing.upper r
  let B := Noncrossing.lower r
  have hU : IsOpen (LocalSectors.box r) := isOpen_Ioo.prod isOpen_Ioo
  have h0 : (0 : Plane) ∈ LocalSectors.box r := by
    constructor <;> constructor <;> dsimp <;> linarith
  have hA : IsPreconnected A :=
    ((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo 0 r)).isPreconnected
  have hB : IsPreconnected B :=
    ((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo (-r) 0)).isPreconnected
  have hpart : LocalSectors.box r \ frontier P = A ∪ B := by
    ext z
    have hh := Set.ext_iff.mp hchart z
    simp only [mem_inter_iff,mem_setOf_eq] at hh
    constructor
    · rintro ⟨hz,hn⟩
      have hne : z.2 ≠ 0 := fun h => hn (hh.mpr ⟨hz,h⟩).2
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hz.1,hz.2.1,h⟩
      · exact Or.inl ⟨hz.1,h,hz.2.2⟩
    · rintro (h | h)
      · have hz : z ∈ LocalSectors.box r :=
          ⟨h.1,by constructor <;> linarith [h.2.1,h.2.2]⟩
        exact ⟨hz,fun hf => (ne_of_gt h.2.1) (hh.mp ⟨hz,hf⟩).2⟩
      · have hz : z ∈ LocalSectors.box r :=
          ⟨h.1,by constructor <;> linarith [h.2.1,h.2.2]⟩
        exact ⟨hz,fun hf => (ne_of_lt h.2.2) (hh.mp ⟨hz,hf⟩).2⟩
  have hin (z : Plane) (hz : z ∈ LocalSectors.box r) (hi : z ∈ interior P) : z.2 ≠ 0 := by
    intro h
    have hf := (Set.ext_iff.mp hchart z).mpr ⟨hz,h⟩
    have hfront := hf.2
    rw [hc.frontier_eq] at hfront
    exact hfront.2 hi
  rcases two_side_choice P (LocalSectors.box r) A B 0 hc hreg hU h0 hp hA hB hpart with h | h
  · left
    intro z hz
    constructor
    · intro hi
      rcases lt_or_gt_of_ne (hin z hz hi) with hn | hy
      · exact False.elim (h.2 (show z ∈ B from ⟨hz.1,hz.2.1,hn⟩) (interior_subset hi))
      · exact hy
    · intro hy
      exact h.1 (show z ∈ A from ⟨hz.1,hy,hz.2.2⟩)
  · right
    intro z hz
    constructor
    · intro hi
      rcases lt_or_gt_of_ne (hin z hz hi) with hy | hn
      · exact hy
      · exact False.elim (h.2 (show z ∈ A from ⟨hz.1,hn,hz.2.2⟩) (interior_subset hi))
    · intro hy
      exact h.1 (show z ∈ B from ⟨hz.1,hz.2.1,hy⟩)

/-- In the independent-ray chart, interior membership is exactly inner
or exactly outer, including the exclusion of the boundary rays. -/
theorem corner_interior_choice (P : Set Plane) {r : ℝ} (hr : 0 < r)
    (hc : IsClosed P) (hreg : closure (interior P) = P)
    (hp : (0 : Plane) ∈ frontier P)
    (hchart : LocalSectors.box r ∩ frontier P =
      LocalSectors.box r ∩ LocalSectors.rays) :
    (∀ z ∈ LocalSectors.box r, z ∈ interior P ↔ z ∈ LocalSectors.inner r) ∨
    (∀ z ∈ LocalSectors.box r, z ∈ interior P ↔ z ∈ LocalSectors.outer r) := by
  have h0 : (0 : Plane) ∈ LocalSectors.box r := by
    constructor <;> constructor <;> dsimp <;> linarith
  have hpart : LocalSectors.box r \ frontier P =
      LocalSectors.inner r ∪ LocalSectors.outer r := by
    rw [← LocalSectors.sides_partition]
    ext z
    have hz := Set.ext_iff.mp hchart z
    simp only [mem_diff,mem_inter_iff] at hz ⊢
    tauto
  have hmem (z : Plane) (hz : z ∈ LocalSectors.box r) (hi : z ∈ interior P) :
      z ∈ LocalSectors.inner r ∪ LocalSectors.outer r := by
    rw [← hpart]
    refine ⟨hz,?_⟩
    rw [hc.frontier_eq]
    exact fun h => h.2 hi
  rcases two_side_choice P (LocalSectors.box r) (LocalSectors.inner r)
    (LocalSectors.outer r) 0 hc hreg (isOpen_Ioo.prod isOpen_Ioo) h0 hp
    (LocalSectors.inner_preconnected r) (LocalSectors.outer_preconnected hr) hpart with h | h
  · left
    intro z hz
    exact ⟨fun hi => (hmem z hz hi).resolve_right
      (fun ho => h.2 ho (interior_subset hi)),fun hi => h.1 hi⟩
  · right
    intro z hz
    exact ⟨fun hi => (hmem z hz hi).resolve_left
      (fun ho => h.2 ho (interior_subset hi)),fun hi => h.1 hi⟩

def signedLine (a b z : Plane) : ℝ :=
  det (b.1-a.1,b.2-a.2) (z.1-a.1,z.2-a.2)

/-- A germ of the interior along an oriented straight line. The witness
neighborhood may shrink; no numerical radius is built into the bit. -/
def SideAt (P : Set Plane) (a b p : Plane) (left : Bool) : Prop :=
  ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧
    ∀ z ∈ U, z ∈ interior P ↔
      (if left then 0 < signedLine a b z else signedLine a b z < 0)

theorem sideAt_open (P : Set Plane) (a b : Plane) (left : Bool) :
    IsOpen {p : Plane | SideAt P a b p left} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨U,hU,hp,h⟩
  exact Filter.mem_of_superset (hU.mem_nhds hp)
    (fun q hq => ⟨U,hU,hq,h⟩)

/-- Translation along the supporting line leaves its determinant unchanged. -/
theorem signedLine_chart (a b : Plane) (t : ℝ) (z : Plane) :
    signedLine a b (affine (edgePoint a b t) (b.1-a.1,b.2-a.2)
      (-(b.2-a.2),b.1-a.1) z) =
    ((b.1-a.1)^2+(b.2-a.2)^2)*z.2 := by
  dsimp [signedLine,det,affine,edgePoint]
  ring

theorem direction_ne_zero (a b : Plane) (hab : a ≠ b) :
    ((b.1-a.1,b.2-a.2) : Plane) ≠ 0 := by
  intro h
  apply hab
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext <;> dsimp at hx hy <;> linarith

def edgeChart (a b : Plane) (t : ℝ) (hab : a ≠ b) : Plane ≃ₜ Plane :=
  chart (edgePoint a b t) (b.1-a.1,b.2-a.2)
    (-(b.2-a.2),b.1-a.1)
    (ne_of_gt (perpendicular_det_pos _ (direction_ne_zero a b hab)))

theorem edgeChart_zero (a b : Plane) (t : ℝ) (hab : a ≠ b) :
    edgeChart a b t hab 0 = edgePoint a b t := by
  ext <;> simp [edgeChart,chart,affine]

theorem direction_norm_pos (a b : Plane) (hab : a ≠ b) :
    0 < (b.1-a.1)^2+(b.2-a.2)^2 := by
  have h := perpendicular_det_pos _ (direction_ne_zero a b hab)
  dsimp [det] at h
  nlinarith

/-- Pinned Mathlib exposes mul_neg_iff but not its positive-left specialization. -/
theorem mul_neg_iff_pos_left {a b : ℝ} (ha : 0 < a) :
    a*b < 0 ↔ b < 0 := by
  rw [mul_neg_iff]
  simp [ha,not_lt_of_ge ha.le]

/-- A straight chart gives a side germ along the specified raw direction.
The chart here is the same positive-determinant perpendicular chart used
in the verified geometry modules, not an arbitrary affine frame. -/
theorem sideAt_of_straight_chart (P : Set Plane) (a b : Plane) (t : ℝ)
    (hab : a ≠ b)
    (hc : IsClosed P) (hreg : closure (interior P) = P)
    (hp : edgePoint a b t ∈ frontier P)
    {r : ℝ} (hr : 0 < r)
    (hchart : LocalSectors.box r ∩ frontier ((edgeChart a b t hab) ⁻¹' P) =
        LocalSectors.box r ∩ {z : Plane | z.2 = 0}) :
    ∃ left : Bool, SideAt P a b (edgePoint a b t) left := by
  let F := edgeChart a b t hab
  have hF0 : F (0,0) = edgePoint a b t := edgeChart_zero a b t hab
  have hc' := hc.preimage F.continuous
  have hr' : closure (interior (F ⁻¹' P)) = F ⁻¹' P := by
    rw [← F.preimage_interior,← F.preimage_closure,hreg]
  have hp' : (0 : Plane) ∈ frontier (F ⁻¹' P) := by
    rw [← F.preimage_frontier]
    change F (0,0) ∈ frontier P
    rw [hF0]
    exact hp
  have hd := direction_norm_pos a b hab
  have hval (z : Plane) : signedLine a b (F z) =
      ((b.1-a.1)^2+(b.2-a.2)^2)*z.2 := signedLine_chart a b t z
  have h0 : (0 : Plane) ∈ LocalSectors.box r := by
    constructor <;> constructor <;> dsimp <;> linarith
  have hU : IsOpen (F '' LocalSectors.box r) :=
    F.isOpen_image.mpr (isOpen_Ioo.prod isOpen_Ioo)
  have hpU : edgePoint a b t ∈ F '' LocalSectors.box r := ⟨0,h0,hF0⟩
  rcases straight_interior_choice (F ⁻¹' P) hr hc' hr' hp' hchart with h | h
  · refine ⟨true,F '' LocalSectors.box r,hU,hpU,?_⟩
    rintro z ⟨w,hw,rfl⟩
    have he := h w hw
    rw [← F.preimage_interior] at he
    change F w ∈ interior P ↔ 0 < signedLine a b (F w)
    rw [hval]
    exact he.trans (mul_pos_iff_of_pos_left hd).symm
  · refine ⟨false,F '' LocalSectors.box r,hU,hpU,?_⟩
    rintro z ⟨w,hw,rfl⟩
    have he := h w hw
    rw [← F.preimage_interior] at he
    change F w ∈ interior P ↔ signedLine a b (F w) < 0
    rw [hval]
    exact he.trans (mul_neg_iff_pos_left hd).symm


/-- Any open neighborhood of a point on the raw line contains a point
strictly to its left. The explicit perpendicular chart is enough. -/
theorem positive_sample (a b : Plane) (t : ℝ) (hab : a ≠ b)
    (U : Set Plane) (hU : IsOpen U) (hp : edgePoint a b t ∈ U) :
    ∃ z ∈ U, 0 < signedLine a b z := by
  let F := edgeChart a b t hab
  have hopen : IsOpen (F ⁻¹' U) := F.isOpen_preimage.mpr hU
  have h0 : (0 : Plane) ∈ F ⁻¹' U := by
    change F 0 ∈ U
    rw [edgeChart_zero]
    exact hp
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hz : ((0,r/2) : Plane) ∈ LocalSectors.box r := by
    constructor <;> constructor <;> dsimp <;> linarith
  have hm : F (0,r/2) ∈ U := hball (by
    rw [← box_eq_ball]
    exact hz)
  refine ⟨F (0,r/2),hm,?_⟩
  change 0 < signedLine a b (affine (edgePoint a b t)
    (b.1-a.1,b.2-a.2) (-(b.2-a.2),b.1-a.1) (0,r/2))
  rw [signedLine_chart]
  exact mul_pos (direction_norm_pos a b hab) (half_pos hr)

theorem sideAt_unique (P : Set Plane) (a b : Plane) (t : ℝ)
    (hab : a ≠ b) (l m : Bool)
    (hl : SideAt P a b (edgePoint a b t) l)
    (hm : SideAt P a b (edgePoint a b t) m) : l = m := by
  obtain ⟨U,hU,hpU,hUside⟩ := hl
  obtain ⟨W,hW,hpW,hWside⟩ := hm
  obtain ⟨z,hz,hpos⟩ := positive_sample a b t hab (U ∩ W)
    (hU.inter hW) ⟨hpU,hpW⟩
  have h := (hUside z hz.1).symm.trans (hWside z hz.2)
  cases l <;> cases m <;> simp_all [not_lt_of_ge hpos.le]

/-- The unique side germ is constant on the whole relative interior.
Open-set separation on Ioo is used instead of choosing a finite
cover of a noncompact open segment. -/
theorem sideAt_constant (P : Set Plane) (a b : Plane) (hab : a ≠ b)
    (hex : ∀ t : ℝ, 0 < t → t < 1 →
      ∃ l : Bool, SideAt P a b (edgePoint a b t) l) :
    ∃ l : Bool, ∀ t : ℝ, 0 < t → t < 1 →
      SideAt P a b (edgePoint a b t) l := by
  let A : Set ℝ := {t | SideAt P a b (edgePoint a b t) true}
  let B : Set ℝ := {t | SideAt P a b (edgePoint a b t) false}
  have hcont : Continuous (edgePoint a b) :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have hA : IsOpen A := (sideAt_open P a b true).preimage hcont
  have hB : IsOpen B := (sideAt_open P a b false).preimage hcont
  have hdis : Disjoint A B := Set.disjoint_left.mpr (fun t htA htB =>
    Bool.noConfusion (sideAt_unique P a b t hab true false htA htB))
  have hcover : Ioo (0 : ℝ) 1 ⊆ A ∪ B := by
    intro t ht
    obtain ⟨l,hl⟩ := hex t ht.1 ht.2
    cases l
    · exact Or.inr hl
    · exact Or.inl hl
  rcases (isPreconnected_Ioo : IsPreconnected (Ioo (0 : ℝ) 1)).subset_or_subset
    hA hB hdis hcover with h | h
  · exact ⟨true,fun t ht0 ht1 => h ⟨ht0,ht1⟩⟩
  · exact ⟨false,fun t ht0 ht1 => h ⟨ht0,ht1⟩⟩

/-- A specified local raw-edge boundary produces the perpendicular chart
required by the preceding results. Reuse horizontal_neighborhood, rather
than introduce a second straight-boundary transport. -/
theorem sideAt_of_raw_neighborhood (P : Set Plane) (a b : Plane)
    (hab : a ≠ b) (hc : IsClosed P) (hreg : closure (interior P) = P)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hp : edgePoint a b t ∈ frontier P)
    (N : Set Plane) (hN : IsOpen N) (hpN : edgePoint a b t ∈ N)
    (hline : N ∩ frontier P = N ∩ edgeSet a b) :
    ∃ l : Bool, SideAt P a b (edgePoint a b t) l := by
  let F := edgeChart a b t hab
  have hF0 : F 0 = edgePoint a b t := edgeChart_zero a b t hab
  have hFa : F (-t,0) = a := by
    apply Prod.ext <;> dsimp [F,edgeChart,chart,affine,edgePoint] <;> ring
  have hFb : F (1-t,0) = b := by
    apply Prod.ext <;> dsimp [F,edgeChart,chart,affine,edgePoint] <;> ring
  have hseg : F '' (Icc (-t) (1-t) ×ˢ ({0} : Set ℝ)) = edgeSet a b := by
    rw [← LineBoundaryTransport.horizontal_segment (-t) (1-t) (by linarith)]
    change affine _ _ _ '' edgeSet (-t,0) (1-t,0) = _
    rw [affine_image_edge]
    change edgeSet (F (-t,0)) (F (1-t,0)) = _
    rw [hFa,hFb]
  have hopen : IsOpen (F ⁻¹' N) := F.isOpen_preimage.mpr hN
  have hzero : (0 : Plane) ∈ F ⁻¹' N := by
    change F 0 ∈ N
    rwa [hF0]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let r := min ε (min t (1-t))
  have hr : 0 < r := lt_min hε (lt_min ht0 (sub_pos.mpr ht1))
  have hbox : LocalSectors.box r ⊆ F ⁻¹' N := by
    rw [box_eq_ball]
    exact (Metric.ball_subset_ball (min_le_left ε _)).trans hball
  have hnorm : LocalSectors.box r ∩ frontier (F ⁻¹' P) =
      LocalSectors.box r ∩ {z : Plane | z.2 = 0} := by
    have hL : r ≤ -(-t) := by
      rw [neg_neg]
      exact (min_le_right ε _).trans (min_le_left t (1-t))
    have hR : r ≤ 1-t := (min_le_right ε _).trans (min_le_right t (1-t))
    rw [← LineBoundaryTransport.interval_in_box hL hR,← F.preimage_frontier]
    ext z
    apply and_congr_right
    intro hz
    have hn : F z ∈ N := hbox hz
    have he := Set.ext_iff.mp hline (F z)
    rw [← hseg] at he
    simpa only [mem_inter_iff,hn,true_and,mem_preimage,F.injective.mem_set_image] using he
  exact sideAt_of_straight_chart P a b t hab hc hreg hp hr hnorm


theorem signedLine_reverse (a b z : Plane) :
    signedLine b a z = -signedLine a b z := by
  dsimp [signedLine,det]
  ring

theorem signedLine_subsegment (a b z : Plane) (u w : ℝ) :
    signedLine (edgePoint a b u) (edgePoint a b w) z =
      (w-u)*signedLine a b z := by
  dsimp [signedLine,det,edgePoint]
  ring

/-- Restricting an oriented raw edge to a positive-length cell does
not change its local interior bit. -/
theorem sideAt_subsegment (P : Set Plane) (a b p : Plane)
    (u w : ℝ) (huw : u < w) (l : Bool)
    (h : SideAt P a b p l) :
    SideAt P (edgePoint a b u) (edgePoint a b w) p l := by
  obtain ⟨U,hU,hp,hside⟩ := h
  refine ⟨U,hU,hp,?_⟩
  intro z hz
  rw [signedLine_subsegment]
  have hpos : 0 < w-u := sub_pos.mpr huw
  cases l
  · exact (hside z hz).trans (mul_neg_iff_pos_left hpos).symm
  · exact (hside z hz).trans (mul_pos_iff_of_pos_left hpos).symm

theorem sideAt_reverse (P : Set Plane) (a b p : Plane) (l : Bool)
    (h : SideAt P a b p l) :
    SideAt P b a p (!l) := by
  obtain ⟨U,hU,hp,hside⟩ := h
  refine ⟨U,hU,hp,?_⟩
  intro z hz
  cases l
  · change z ∈ interior P ↔ 0 < signedLine b a z
    rw [signedLine_reverse,neg_pos]
    exact hside z hz
  · change z ∈ interior P ↔ signedLine b a z < 0
    rw [signedLine_reverse,neg_lt_zero]
    exact hside z hz

/-- Once two distinct owners have been oriented interior-left, equality
of unordered endpoints forces opposite directions. No second common
affine chart or comparison of raw parameters is needed. -/
theorem left_germs_force_swap (P Q : Set Plane) (a b c d : Plane)
    (hab : a ≠ b) (he : ({a,b} : Set Plane) = {c,d})
    (hdis : Disjoint (interior P) (interior Q))
    (hP : SideAt P a b (edgePoint a b (1/2)) true)
    (hQ : SideAt Q c d (edgePoint c d (1/2)) true) :
    a = d ∧ b = c := by
  rcases CellFaceOrder.endpoints_same_or_swapped a b c d hab he with h | h
  · obtain ⟨hac,hbd⟩ := h
    subst c
    subst d
    obtain ⟨U,hU,hpU,hsU⟩ := hP
    obtain ⟨W,hW,hpW,hsW⟩ := hQ
    obtain ⟨z,hz,hpos⟩ := positive_sample a b (1/2) hab
      (U ∩ W) (hU.inter hW) ⟨hpU,hpW⟩
    have h1 : z ∈ interior P := (hsU z hz.1).mpr hpos
    have h2 : z ∈ interior Q := (hsW z hz.2).mpr hpos
    exact False.elim (Set.disjoint_left.mp hdis h1 h2)
  · exact h


/-- Obtain one orientation bit for each raw edge, using the actual
boundary witness. The bit is not an extra hypothesis about the polygon.
The same proof applies to the auxiliary exterior, which is closed and
regular closed but need not be compact. -/
theorem raw_edge_side (P : Set Plane) {n : ℕ} (v : Fin n → Plane)
    (hn : 3 ≤ n) (hv : Function.Injective v)
    (hb : frontier P = ⋃ k, ProblemStatement.edge v k)
    (hs : ∀ k l, k ≠ l → ∀ x ∈ ProblemStatement.edge v k ∩ ProblemStatement.edge v l,
      (x = v k ∨ x = v (ProblemStatement.next k)) ∧
      (x = v l ∨ x = v (ProblemStatement.next l)))
    (hc : IsClosed P) (hreg : closure (interior P) = P)
    (k : Fin n) :
    ∃ l : Bool, ∀ t : ℝ, 0 < t → t < 1 →
      SideAt P (v k) (v (ProblemStatement.next k))
        (edgePoint (v k) (v (ProblemStatement.next k)) t) l := by
  classical
  let a := v k
  let b := v (ProblemStatement.next k)
  have hab : a ≠ b := by
    intro h
    exact SimplePolygonLocal.next_ne_self hn k ((hv h).symm)
  apply sideAt_constant P a b hab
  intro t ht0 ht1
  let p := edgePoint a b t
  have hp : p ∈ edgeSet a b := ⟨t,⟨ht0.le,ht1.le⟩,rfl⟩
  have hpa : p ≠ a := by
    intro h
    have he : edgePoint a b t = edgePoint a b 0 := by
      change p = _
      rw [h]
      simp [edgePoint]
    exact (ne_of_gt ht0) (CellOwnerWitness.edgePoint_injective a b hab he)
  have hpb : p ≠ b := by
    intro h
    have he : edgePoint a b t = edgePoint a b 1 := by
      change p = _
      rw [h]
      simp [edgePoint]
    exact (ne_of_lt ht1) (CellOwnerWitness.edgePoint_injective a b hab he)
  have hraw : frontier P = ⋃ i, edgeSet (v i) (v (ProblemStatement.next i)) := by
    simpa only [SimplePolygonLocal.edgeSet_eq_segment,ProblemStatement.edge] using hb
  have hpf : p ∈ frontier P := by
    rw [hraw]
    exact mem_iUnion.mpr ⟨k,hp⟩
  obtain ⟨r,hr,hloc⟩ := finite_edges_localization
    (Finset.univ : Finset (Fin n)) v (fun i => v (ProblemStatement.next i)) p
  have hline : Metric.ball p r ∩ frontier P = Metric.ball p r ∩ edgeSet a b := by
    ext x
    apply and_congr_right
    intro hx
    constructor
    · intro hxf
      have hxi : x ∈ ⋃ i ∈ (Finset.univ : Finset (Fin n)),
          edgeSet (v i) (v (ProblemStatement.next i)) := by
        rw [hraw] at hxf
        simpa using hxf
      obtain ⟨i,_,hi,hx'⟩ := (hloc x hx).mp hxi
      have hik : i = k := by
        by_contra hne
        have he := hs k i (Ne.symm hne) p (by
          simpa only [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment]
            using (show p ∈ edgeSet a b ∩ edgeSet (v i) (v (ProblemStatement.next i)) from ⟨hp,hi⟩))
        exact he.1.elim hpa hpb
      subst i
      exact hx'
    · intro h
      rw [hraw]
      exact mem_iUnion.mpr ⟨k,h⟩
  exact sideAt_of_raw_neighborhood P a b hab hc hreg t ht0 ht1 hpf
    (Metric.ball p r) Metric.isOpen_ball (Metric.mem_ball_self hr) hline

end
end PolygonDissection.CellOrientation
end

section
-- Source: PolygonDissection/LocalRotationCover.lean
-- import hoisted: import PolygonDissection.CellFaceOrder

open Set
namespace PolygonDissection.LocalRotationCover
open LocalPolygonGeometry CellOwnerWitness CellFaceOrder GeometricSubdivision
open AffineSectorTransport
noncomputable section

/-- A small punctured coordinate box is preconnected. Use four overlapping
convex rectangles, not an angle parameter, radial retraction or rank theorem. -/
def smallBox (p : Plane) (r : ℝ) : Set Plane :=
  Ioo (p.1-r) (p.1+r) ×ˢ Ioo (p.2-r) (p.2+r)

theorem punctured_box (p : Plane) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (smallBox p r \ {p}) := by
  let A : Set Plane := Ioo (p.1-r) (p.1+r) ×ˢ Ioo p.2 (p.2+r)
  let B : Set Plane := Ioo (p.1-r) p.1 ×ˢ Ioo (p.2-r) (p.2+r)
  let C : Set Plane := Ioo (p.1-r) (p.1+r) ×ˢ Ioo (p.2-r) p.2
  let E : Set Plane := Ioo p.1 (p.1+r) ×ˢ Ioo (p.2-r) (p.2+r)
  have hA : IsPreconnected A :=
    ((convex_Ioo (𝕜 := ℝ) _ _).prod (convex_Ioo _ _)).isPreconnected
  have hB : IsPreconnected B :=
    ((convex_Ioo (𝕜 := ℝ) _ _).prod (convex_Ioo _ _)).isPreconnected
  have hC : IsPreconnected C :=
    ((convex_Ioo (𝕜 := ℝ) _ _).prod (convex_Ioo _ _)).isPreconnected
  have hE : IsPreconnected E :=
    ((convex_Ioo (𝕜 := ℝ) _ _).prod (convex_Ioo _ _)).isPreconnected
  let x : Plane := (p.1-r/2,p.2+r/2)
  let y : Plane := (p.1-r/2,p.2-r/2)
  let z : Plane := (p.1+r/2,p.2-r/2)
  have hxA : x ∈ A := by
    change (p.1-r/2 ∈ Ioo (p.1-r) (p.1+r)) ∧
      (p.2+r/2 ∈ Ioo p.2 (p.2+r))
    constructor <;> constructor <;> linarith
  have hxB : x ∈ B := by
    change (p.1-r/2 ∈ Ioo (p.1-r) p.1) ∧
      (p.2+r/2 ∈ Ioo (p.2-r) (p.2+r))
    constructor <;> constructor <;> linarith
  have hyB : y ∈ B := by
    change (p.1-r/2 ∈ Ioo (p.1-r) p.1) ∧
      (p.2-r/2 ∈ Ioo (p.2-r) (p.2+r))
    constructor <;> constructor <;> linarith
  have hyC : y ∈ C := by
    change (p.1-r/2 ∈ Ioo (p.1-r) (p.1+r)) ∧
      (p.2-r/2 ∈ Ioo (p.2-r) p.2)
    constructor <;> constructor <;> linarith
  have hzC : z ∈ C := by
    change (p.1+r/2 ∈ Ioo (p.1-r) (p.1+r)) ∧
      (p.2-r/2 ∈ Ioo (p.2-r) p.2)
    constructor <;> constructor <;> linarith
  have hzE : z ∈ E := by
    change (p.1+r/2 ∈ Ioo p.1 (p.1+r)) ∧
      (p.2-r/2 ∈ Ioo (p.2-r) (p.2+r))
    constructor <;> constructor <;> linarith
  have hconn : IsPreconnected (((A ∪ B) ∪ C) ∪ E) :=
    IsPreconnected.union z (Or.inr hzC) hzE
      (IsPreconnected.union y (Or.inr hyB) hyC
        (IsPreconnected.union x hxA hxB hA hB) hC) hE
  convert hconn using 1
  ext w
  constructor
  · rintro ⟨hw,hn⟩
    have hn' : w ≠ p := hn
    by_cases hleft : w.1 < p.1
    · exact Or.inl (Or.inl (Or.inr ⟨⟨hw.1.1,hleft⟩,hw.2⟩))
    by_cases hright : p.1 < w.1
    · exact Or.inr ⟨⟨hright,hw.1.2⟩,hw.2⟩
    have hx : w.1 = p.1 := le_antisymm (le_of_not_gt hright) (le_of_not_gt hleft)
    have hy : w.2 ≠ p.2 := fun h => hn' (Prod.ext hx h)
    rcases lt_or_gt_of_ne hy with h | h
    · exact Or.inl (Or.inr ⟨hw.1,hw.2.1,h⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨hw.1,h,hw.2.2⟩))
  · rintro (((h | h) | h) | h)
    · exact ⟨⟨h.1,⟨by linarith [h.2.1],h.2.2⟩⟩,
        fun he => (ne_of_gt h.2.1) (congrArg Prod.snd he)⟩
    · exact ⟨⟨⟨h.1.1,by linarith [h.1.2]⟩,h.2⟩,
        fun he => (ne_of_lt h.1.2) (congrArg Prod.fst he)⟩
    · exact ⟨⟨h.1,⟨h.2.1,by linarith [h.2.2]⟩⟩,
        fun he => (ne_of_lt h.2.2) (congrArg Prod.snd he)⟩
    · exact ⟨⟨⟨by linarith [h.1.1],h.1.2⟩,h.2⟩,
        fun he => (ne_of_gt h.1.1) (congrArg Prod.fst he)⟩

/-- A finite closed cover near a vertex: if each overlap away from the
vertex links its two incident owner occurrences by one rotation step
(in either direction), every forward-invariant predicate on that fiber
is constant. This does not use a degree bound or a cyclic angular order. -/
theorem local_label_constant {X I H : Type*} [TopologicalSpace X] [Finite I]
    (Q : I → Set X) (S : Set X) (owner : H → I) (r : H → H)
    (hc : ∀ i, IsClosed (Q i)) (hS : IsPreconnected S)
    (hcover : S ⊆ ⋃ i, Q i)
    (howner : Function.Injective owner)
    (htouch : ∀ a : H, (S ∩ Q (owner a)).Nonempty)
    (hocc : ∀ i, (S ∩ Q i).Nonempty → ∃ a : H, owner a = i)
    (hoverlap : ∀ a b : H, a ≠ b → (S ∩ (Q (owner a) ∩ Q (owner b))).Nonempty →
      r a = b ∨ r b = a)
    (P : H → Prop) (hstep : ∀ a, P (r a) ↔ P a) :
    ∀ a b : H, P a ↔ P b := by
  classical
  let c : I → Prop := fun i => ∃ a : H, owner a = i ∧ P a
  have hlabel (a : H) : c (owner a) ↔ P a := by
    constructor
    · rintro ⟨b,hb,hP⟩
      exact howner hb ▸ hP
    · intro h
      exact ⟨a,rfl,h⟩
  have hcompat (i j : I) (x : X) (hx : x ∈ S) (hi : x ∈ Q i) (hj : x ∈ Q j) :
      c i = c j := by
    obtain ⟨a,ha⟩ := hocc i ⟨x,hx,hi⟩
    obtain ⟨b,hb⟩ := hocc j ⟨x,hx,hj⟩
    rw [← ha,← hb]
    apply propext
    apply (hlabel a).trans
    apply Iff.trans _ (hlabel b).symm
    by_cases he : a = b
    · rw [he]
    · have hx' : (S ∩ (Q (owner a) ∩ Q (owner b))).Nonempty :=
        ⟨x,hx,ha.symm ▸ hi,hb.symm ▸ hj⟩
      rcases hoverlap a b he hx' with h | h
      · rw [← h]
        exact (hstep a).symm
      · rw [← h]
        exact hstep b
  intro a b
  have h := FiniteClosedCover.label_constant S Q c hS hc hcover hcompat (htouch a) (htouch b)
  exact (hlabel a).symm.trans ((Iff.of_eq h).trans (hlabel b))


/-- A closed finite family can be localized with each index retained.
The existing existential localization theorem does not retain a
specified index of a point's membership. -/
theorem localize_membership {X I : Type*} [TopologicalSpace X] [Finite I]
    (K : I → Set X) (hc : ∀ i, IsClosed (K i)) (p : X) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ i x, x ∈ U → x ∈ K i → p ∈ K i := by
  classical
  let B : Set X := ⋃ i : {i : I // p ∉ K i}, K i.val
  have hB : IsClosed B := isClosed_iUnion_of_finite (fun i => hc i.val)
  refine ⟨Bᶜ,hB.isOpen_compl,?_,?_⟩
  · intro hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact i.property hi
  · intro i x hx hxi
    by_contra hn
    exact hx (mem_iUnion.mpr ⟨⟨i,hn⟩,hxi⟩)

/-- On a finite domain, an injective forward step preserves membership
in any forward-closed predicate in both directions. No cycle enumeration. -/
theorem forward_iff {H : Type*} [Finite H] (r : H → H)
    (hinj : Function.Injective r) (P : H → Prop)
    (hstep : ∀ a, P a → P (r a)) (a : H) : P (r a) ↔ P a := by
  let f : {a : H // P a} → {a : H // P a} := fun a => ⟨r a.val,hstep a.val a.property⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (hinj (congrArg Subtype.val h))
  have hs := Finite.surjective_of_injective hf
  refine ⟨?_,hstep a⟩
  intro ha
  obtain ⟨b,hb⟩ := hs ⟨r a,ha⟩
  have he : r b.val = r a := congrArg Subtype.val hb
  exact hinj he ▸ b.property

theorem local_rotation_reaches {X I H : Type*} [TopologicalSpace X]
    [Finite I] [Finite H] (Q : I → Set X) (S : Set X)
    (owner : H → I) (r : H → H) (hinj : Function.Injective r)
    (hc : ∀ i, IsClosed (Q i)) (hS : IsPreconnected S)
    (hcover : S ⊆ ⋃ i, Q i) (howner : Function.Injective owner)
    (htouch : ∀ a : H, (S ∩ Q (owner a)).Nonempty)
    (hocc : ∀ i, (S ∩ Q i).Nonempty → ∃ a : H, owner a = i)
    (hoverlap : ∀ a b : H, a ≠ b → (S ∩ (Q (owner a) ∩ Q (owner b))).Nonempty →
      r a = b ∨ r b = a) :
    ∀ a b : H, ∃ m : ℕ, (r^[m]) a = b := by
  intro a b
  let P : H → Prop := fun d => ∃ m : ℕ, (r^[m]) a = d
  have hstep (d : H) (hd : P d) : P (r d) := by
    obtain ⟨m,hm⟩ := hd
    exact ⟨m+1,by rw [Function.iterate_succ_apply',hm]⟩
  have h := local_label_constant Q S owner r hc hS hcover howner htouch hocc hoverlap
    P (forward_iff r hinj P hstep) a b
  exact h.mp ⟨0,rfl⟩

/-- Exact subdivision covers even the raw vertices, not only nonvertex
points. This interface is useful for the incident-owner fiber. -/
theorem raw_cell_cover (V : Finset Plane) (a b : Plane) (s : Finset ℝ)
    (hs : ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ edgePoint a b t ∈ V)
    (ha : a ∈ V) (hb : b ∈ V) (x : Plane) (hx : x ∈ edgeSet a b) :
    ∃ c : ParamCell s, x ∈ cellSet a b c := by
  have h0 : 0 ∈ s := (hs 0).mpr ⟨le_refl _,zero_le_one,by simpa [edgePoint] using ha⟩
  have h1 : 1 ∈ s := (hs 1).mpr ⟨zero_le_one,le_refl _,by simpa [edgePoint] using hb⟩
  obtain ⟨t,ht,rfl⟩ := hx
  obtain ⟨u,hu,w,hw,hut,htw,huw,hgap⟩ :=
    ExactEdgeSubdivision.closed_cell_cover s h0 h1 t ht.1 ht.2
  exact ⟨⟨(⟨u,hu⟩,⟨w,hw⟩),huw,hgap⟩,t,⟨hut,htw⟩,rfl⟩

theorem boundary_cell_cover {I : Type*} (Q : I → Set Plane)
    (n : I → ℕ) (v : ∀ i, Fin (n i) → Plane)
    (s : ∀ i, Fin (n i) → Finset ℝ) (V : Finset Plane)
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V) (i : I) (x : Plane)
    (hx : x ∈ frontier (Q i)) :
    ∃ d : Occurrence n s, d.1 = i ∧ x ∈ occurrenceSet v s d := by
  rw [hb i] at hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx
  rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment] at hk
  obtain ⟨c,hc⟩ := raw_cell_cover V _ _ (s i k) (hex i k)
    (hvmem i k) (hvmem i (ProblemStatement.next k)) x hk
  exact ⟨⟨i,⟨k,c⟩⟩,rfl,hc⟩


theorem smallBox_eq_ball (p : Plane) (r : ℝ) :
    smallBox p r = Metric.ball p r := by
  ext z
  simp only [smallBox,mem_prod,mem_Ioo,Metric.mem_ball,Prod.dist_eq,Real.dist_eq,
    max_lt_iff,abs_lt]
  constructor <;> rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem punctured_ball (p : Plane) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball p r \ {p}) := by
  rw [← smallBox_eq_ball]
  exact punctured_box p hr

end
end PolygonDissection.LocalRotationCover
end

section
-- Source: PolygonDissection/Research/CornerDeletion/LowerBound.lean
-- import hoisted: import PolygonDissection.Research.CornerDeletion.CornerBudget

/-! # Counting marks and the regular-polygon lower bound

The number of pieces enters through just one equation on the sum of edge
weights. The graph itself does not certify that equation or geometric
realizability. -/

namespace PolygonDissection.Research.CornerDeletion
open LeafTreeSupport
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (u v : E → V) (P Q : Finset V) (w : E → ℝ)

/-- Straight totals away from the target corners. -/
def marks : Finset V :=
  Finset.univ.filter (fun x => x ∉ P ∧ x ∉ Q ∧ angleSum u v w x = 1)

variable {u v P Q w} {turn : V → ℝ} {side : V → Bool}

omit [DecidableEq V] in
theorem sum_angles (u v : E → V) (w : E → ℝ) (distinct : ∀ e, u e ≠ v e) :
    ∑ x, angleSum u v w x = 2 * ∑ e, w e := by
  unfold angleSum
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have split (x : V) : (if incident u v x e then w e else 0) =
      (if u e = x then w e else 0) + (if v e = x then w e else 0) := by
    by_cases h : u e = x
    · subst x; simp [incident,(distinct e).symm]
    simp [incident,h]
  simp_rw [split]
  simp [Finset.sum_add_distrib,two_mul]

/-- Double counting for arbitrary exterior turns. -/
theorem BipartiteAngles.total_angles (h : BipartiteAngles u v w side P Q turn) :
    2 * (∑ e, w e) = 2 * (Fintype.card V : ℝ) -
      (P.card + ∑ x ∈ P, turn x) - (Q.card + ∑ x ∈ Q, turn x) - (marks u v P Q w).card := by
  have ne (e) : u e ≠ v e :=
    fun eq => Bool.noConfusion ((h.srcSide e).symm.trans ((congrArg side eq).trans (h.dstSide e)))
  have atVertex (x : V) : angleSum u v w x =
      2 - (if x ∈ P then 1 + turn x else 0) - (if x ∈ Q then 1 + turn x else 0) -
        (if x ∈ marks u v P Q w then 1 else 0) := by
    by_cases hp : x ∈ P
    · have hq := Finset.disjoint_left.mp h.balance.disjoint hp
      simp [marks,hp,hq,h.corner x (.inl hp)]; ring
    by_cases hq : x ∈ Q
    · simp [marks,hp,hq,h.corner x (.inr hq)]; ring
    rcases h.other x hp hq with eq|eq <;> norm_num [marks,hp,hq,eq]
  have part (R : Finset V) :
      (∑ x, if x ∈ R then 1 + turn x else 0) = R.card + ∑ x ∈ R, turn x := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_add_distrib]
  rw [← sum_angles u v w ne]
  simp_rw [atVertex]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,part,part,
    Finset.sum_boole]
  simp [mul_comm]

/-- The two exterior turn totals and the piece angle total are the
only global angle inputs. The integer parameter can be signed. -/
theorem BipartiteAngles.euler_marks (h : BipartiteAngles u v w side P Q turn)
    (hp : ∑ x ∈ P, turn x = 2) (hq : ∑ x ∈ Q, turn x = 2)
    (k : ℤ) (loops : ∑ e, w e = (Fintype.card E : ℝ) - 2 * k) :
    2 * euler V E - (marks u v P Q w).card = (P.card : ℤ) + Q.card + 4 - 4 * k := by
  have sum := h.total_angles
  rw [hp,hq,loops] at sum
  unfold euler
  apply (show Function.Injective (fun x : ℤ => (x : ℝ)) from Int.cast_injective)
  push_cast
  linarith

/-- The corner-partition lower bound for a regular pair, including all
open-side and internal flat marks represented in the graph. -/
theorem BipartiteAngles.piece_bound (h : BipartiteAngles u v w side P Q turn)
    {m n : ℕ} (hp : ∀ x ∈ P, turn x = 2 / (m : ℝ)) (hq : ∀ x ∈ Q, turn x = 2 / (n : ℝ))
    (hm : 0 < m) (hn : 0 < n) (pm : P.card = m) (qn : Q.card = n)
    (trueAngle : ∀ e, w e ≠ 1 ∧ w e ≠ 2)
    (k : ℤ) (loops : ∑ e, w e = (Fintype.card E : ℝ) - 2 * k) :
    (m : ℤ) + n + 4 - 4 * k + (marks u v P Q w).card ≤
      2 * (max (m.gcd n) (m.gcd 2 + n.gcd 2) : ℕ) := by
  have tp : ∑ x ∈ P, turn x = 2 := by
    rw [sum_regular_turn P hp,pm,mul_div_cancel_right₀ _ (by positivity : (m : ℝ) ≠ 0)]
  have tq : ∑ x ∈ Q, turn x = 2 := by
    rw [sum_regular_turn Q hq,qn,mul_div_cancel_right₀ _ (by positivity : (n : ℝ) ≠ 0)]
  have eq := h.euler_marks tp tq k loops
  rw [pm,qn] at eq
  have le := h.balance.euler_le_gcd hp hq hm hn pm qn (h.ordinary_degree trueAngle)
  omega

end
end PolygonDissection.Research.CornerDeletion
end

section
-- Source: PolygonDissection/Research/RowGraph/Region.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Weights

/-! # Vertex-side accounting after absorbing the rows without exterior arcs

A region may have several boundary circuits. The parity input concerns
the remaining marks, after absorbing whole even-mark components. -/
namespace PolygonDissection.Research.RowGraph
open Finset ReducedIncidence
open scoped Classical BigOperators
noncomputable section


structure Traffic where
  x : ℕ
  y : ℕ
  c : ℕ
  o : ℕ

def Traffic.cost (t : Traffic) : ℤ := t.x + (t.y : ℤ) + 2 * t.c - t.o

structure Region extends Traffic where
  r : ℕ
  s : ℕ
  χ : ℤ
  e : ℕ

namespace Region
variable (D : Region) {m n : ℕ} {a b : ℝ}

/-- The angle congruence, elementary incidence constraints and topology
used on the vertex side. A disk visits both kinds in one boundary if it
has both kinds of corners. Every region has a boundary. -/
structure Valid (m n : ℕ) : Prop where
  angle : ∃ z : ℤ, 2 * (D.r / (m : ℝ)) - 2 * (D.s / (n : ℝ)) = z ∧
    ((D.r : ℤ) - D.s - z - D.e) % 2 = 0
  marks : D.x = 0 → D.e % 2 = (D.y + D.o) % 2
  odd : D.o ≤ D.c
  euler : D.χ ≤ 1
  disk : D.χ = 1 → 0 < D.r + D.s
  both : D.χ = 1 → 0 < D.r → 0 < D.s → 0 < D.x
  cross : 0 < D.x → 0 < D.r ∧ 0 < D.s
  boundary : D.r = 0 → D.s = 0 → 0 < D.c

def weight (m n : ℕ) (a b : ℝ) :=
  a * (D.r / (m : ℝ)) + b * (D.s / (n : ℝ))

def defect (m n : ℕ) (a b : ℝ) :=
  D.weight m n a b - 2 * D.χ + D.cost

def base : ℝ := if D.χ = 1 then 0 else 1

/-- Every nondisk pays one unit. Saturation there needs the mixed
budget to be maximal. Strictly enlarged pure weights exclude all odd
returns and closed circuits at saturation. -/
theorem local_bound (ok : D.Valid m n) (hm : 3 ≤ m) (hn : 3 ≤ n) (hr : D.r ≤ m) (hs : D.s ≤ n)
    (ha : (A m : ℝ) ≤ a) (hb : (A n : ℝ) ≤ b) (sum : a+b = W m n) :
    D.base ≤ D.defect m n a b ∧
    (D.base = D.defect m n a b →
      (D.χ ≠ 1 → W m n = m.gcd n) ∧
      ((A m : ℝ) < a → (A n : ℝ) < b → D.y = 0 ∧ D.c = 0)) := by
  obtain ⟨z,angle,par⟩ := ok.angle
  have odd := ok.odd
  have chi := ok.euler
  have zero : 0 ≤ D.cost := by unfold Traffic.cost; omega
  have mixed : 0 < D.r → 0 < D.s → 1 ≤ D.weight m n a b ∧
      (m.gcd n < W m n → 1 < D.weight m n a b) :=
    fun rp sp => mixed_cost hm hn rp sp angle ha hb sum
  by_cases mix : 0 < D.r ∧ 0 < D.s
  · obtain ⟨lo,gt⟩ := mixed mix.1 mix.2
    by_cases disc : D.χ = 1
    · have x := ok.both disc mix.1 mix.2
      have one : 1 ≤ D.cost := by unfold Traffic.cost; omega
      have one' : 1 ≤ (D.cost : ℝ) := by exact_mod_cast one
      simp only [base,disc,if_true,defect,Int.cast_one,ne_eq,not_true_eq_false,
        false_implies,true_and]
      refine ⟨by linarith,fun eq _ _ => ?_⟩
      have exactOne : D.cost = 1 := by exact_mod_cast (show (D.cost : ℝ) = 1 by linarith)
      unfold Traffic.cost at exactOne
      omega
    · have chi' : (D.χ : ℝ) ≤ 0 := by exact_mod_cast (show D.χ ≤ 0 by omega)
      have zero' : 0 ≤ (D.cost : ℝ) := by exact_mod_cast zero
      rw [base,if_neg disc,defect]
      refine ⟨by linarith,fun eq => ⟨fun _ => ?_,fun _ _ => ?_⟩⟩
      · have le : m.gcd n ≤ W m n := le_max_right _ _
        exact le_antisymm (le_of_not_gt (fun lt => by linarith [gt lt])) le
      · have cost0 : D.cost = 0 := by exact_mod_cast (show (D.cost : ℝ) = 0 by linarith)
        unfold Traffic.cost at cost0
        omega
  have hx : D.x = 0 := Nat.eq_zero_of_not_pos (fun h => mix (ok.cross h))
  have e := ok.marks hx
  have floor : ((D.y + D.o : ℕ) : ℝ) ≤ D.cost := by
    exact_mod_cast (show ((D.y + D.o : ℕ) : ℤ) ≤ D.cost by unfold Traffic.cost; omega)
  have pure : 2 ≤ D.weight m n a b + D.cost ∧
      (D.χ = 1 → (A m : ℝ) < a → (A n : ℝ) < b → 2 < D.weight m n a b + D.cost) := by
    by_cases rp : 0 < D.r
    · have se : D.s = 0 := by omega
      simp only [se,Nat.cast_zero,zero_div,mul_zero,sub_zero] at angle
      obtain ⟨lo,gt⟩ := pure_cost hm rp hr angle (t := D.y + D.o) (by omega) ha
      simp only [weight,se,Nat.cast_zero,zero_div,mul_zero,add_zero]
      exact ⟨by linarith,fun _ hi _ => by linarith [gt hi]⟩
    have re : D.r = 0 := by omega
    by_cases sp : 0 < D.s
    · have eq : 2 * (D.s / (n : ℝ)) = ((-z : ℤ) : ℝ) := by
        simp only [re,Nat.cast_zero,zero_div,mul_zero] at angle
        rw [Int.cast_neg]; linarith
      obtain ⟨lo,gt⟩ := pure_cost hn sp hs eq (t := D.y + D.o) (by omega) hb
      simp only [weight,re,Nat.cast_zero,zero_div,mul_zero,zero_add]
      exact ⟨by linarith,fun _ _ hi => by linarith [gt hi]⟩
    have se : D.s = 0 := by omega
    have c := ok.boundary re se
    have z0 : z = 0 := by simpa [re,se,eq_comm] using angle
    have two : 2 ≤ D.cost := by unfold Traffic.cost; omega
    simp only [weight,re,se,Nat.cast_zero,zero_div,mul_zero,zero_add]
    exact ⟨by exact_mod_cast two,fun hd => False.elim (by have := ok.disk hd; omega)⟩
  unfold defect base
  by_cases disc : D.χ = 1
  · rw [if_pos disc,disc,Int.cast_one]
    exact ⟨by linarith [pure.1],fun eq => ⟨fun h => (h rfl).elim,
      fun a' b' => by linarith [pure.2 disc a' b']⟩⟩
  rw [if_neg disc]
  have nonpos : (D.χ : ℝ) ≤ 0 := by exact_mod_cast (show D.χ ≤ 0 by omega)
  exact ⟨by linarith [pure.1],fun _ => by exfalso; linarith [pure.1]⟩

end Region
end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/RimBlocks.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.PathCosts

/-! # Restricting shore and parity conditions to one block -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section

open Finset

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

def Separated := ∀ b, ¬ (W.part b).Both

theorem uncrossed (none : W.NoCrossing) (b : W.Block) : (W.part b).NoCrossing := by
  intro c
  rw [← W.record_piece]
  exact none _

theorem meets_iff (b : W.Block) (k : Bool) :
    (W.part b).Meets k ↔ ∃ d, W.block d.1 = b ∧ W.join d = d ∧ W.kind d.1 = k := by
  rw [meets_port]
  constructor
  · rintro ⟨d,h,e⟩
    exact ⟨W.includePort b d,d.1.property,by rw [← W.include_link,h],e⟩
  rintro ⟨d,h,j,e⟩
  refine ⟨(⟨d.1,h⟩,d.2),?_,e⟩
  apply W.include_inj b
  rw [W.include_link]
  exact j

theorem one_shore (sep : W.Separated) {d e : I × Bool} (fd : W.join d = d)
    (fe : W.join e = e) (same : W.block d.1 = W.block e.1) : W.kind d.1 = W.kind e.1 := by
  have ld := (W.meets_iff (W.block d.1) _).mpr ⟨d,rfl,fd,rfl⟩
  have le := (W.meets_iff (W.block d.1) _).mpr ⟨e,same.symm,fe,rfl⟩
  cases h : W.kind d.1 <;> cases i : W.kind e.1
  · rfl
  · exact (sep _ ⟨h ▸ ld,i ▸ le⟩).elim
  · exact (sep _ ⟨i ▸ le,h ▸ ld⟩).elim
  rfl

theorem clean_part {k : Bool} (zero : W.Clean k) (b : W.Block) : (W.part b).Clean k := by
  intro c
  rw [← W.record_piece]
  exact zero _

theorem even_part (none : W.EvenCycles) (b : W.Block) : (W.part b).EvenCycles := by
  intro c
  rw [← W.record_piece]
  exact none _

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/SplitRows.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.PathCosts

/-! # A first mark on every row of one rim -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

/-- Count the gaps directly, without orienting the outer circuits. -/
theorem gap_count {α : ℝ} (o : W.Ordered α) (k : Bool) :
    W.sides k = (univ.filter fun i => W.gap i ∧ W.kind i = k).card := (W.gaps_card o k).symm

def AllSplit (k : Bool) := ∀ i, W.gap i → W.kind i = k → W.mark (W.next i)

omit [Fintype I] in
theorem AllSplit.restrict {W : Wiring I} {k} (h : W.AllSplit k) (B : W.Block) :
    (W.part B).AllSplit k := fun i g t =>
  ((W.embedding B).mark _).mp (h i.val (((W.embedding B).gap i).mpr g) t)

variable {α : ℝ} (o : W.Ordered α) {k : Bool} (sp : W.AllSplit k)
include o sp

theorem split_cost :
    W.sides k ≤ W.tally WalkData.marks ∧
    (W.sides k = W.tally WalkData.marks →
      ∀ j, W.mark j → W.gap (W.next.symm j) ∧ W.kind j = k) := by
  let S := univ.filter (fun i => W.gap i ∧ W.kind i = k)
  let T := univ.filter W.mark
  have sub : S.image W.next ⊆ T := by
    intro i m
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨mem_univ _,sp j (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2⟩
  have n : (S.image W.next).card = W.sides k :=
    (card_image_of_injective S W.next.injective).trans (W.gap_count o k).symm
  have q : W.tally WalkData.marks = T.card := by
    rw [tally,W.total_marks,sum_boole,Nat.cast_id]
  refine ⟨by rw [← n,q]; exact card_le_card sub,?_⟩
  intro eq j hj
  have same := eq_of_subset_of_card_le sub (by rw [n,eq,q])
  have h : j ∈ S.image W.next := same.symm ▸ (show j ∈ T from mem_filter.mpr ⟨mem_univ _,hj⟩)
  obtain ⟨i,m,rfl⟩ := mem_image.mp h
  rw [Equiv.symm_apply_apply,o.shore]
  exact (mem_filter.mp m).2

theorem split_rows (off : ¬W.Meets (!k)) (eq : W.sides k = W.tally WalkData.marks) (i : I) :
    W.kind i = k ∧ (W.gap i ∨ W.mark i) ∧ W.next (W.next i) = i := by
  have first := (W.split_cost o sp).2 eq
  have g : ∃ j, W.next.SameCycle i j ∧ W.gap j := by
    by_contra! no
    obtain ⟨_,_,_,_,_,_,j,hj,m⟩ := o.folds i no
    exact no _ (sameCycle_inv_apply_right.mpr hj) (first _ m).1
  obtain ⟨j,s,t⟩ := g
  have all (z : I) (h : W.next.SameCycle j z) : W.gap z ∨ W.mark z := by
    by_cases v : W.gap z
    · exact .inl v
    exact .inr ⟨(o.rim j t z h).1.trans (o.rim j t _ h.apply_right).1.symm,v⟩
  have side (l) (h : W.gap l) : W.kind l = k := by
    by_contra ne
    exact off ((W.meets_port _).mpr ⟨(l,true),(W.join_eq _).mpr h,Bool.eq_not_of_ne ne⟩)
  have cycle (l : I) (h : W.next.SameCycle j l) (a : W.gap l) :
      W.next (W.next l) = l := by
    have m := sp l a (side _ a)
    apply (o.rim l a _ (.apply_right (.apply_right .rfl))).2
    apply (all _ h.apply_right.apply_right).resolve_right
    intro bad
    have e := (first _ bad).1
    rw [Equiv.symm_apply_apply] at e
    exact m.2 e
  have u := all i s.symm
  refine ⟨u.elim (side _) (fun m => (first _ m).2),u,?_⟩
  rcases u with h|m
  · exact cycle _ s.symm h
  have e := cycle _ (sameCycle_inv_apply_right.mpr s.symm) (first _ m).1
  simpa using congrArg W.next e

/-- At equality the rows have exactly two intervals. Each interval
has one exposed end. Every non-exposed link is a straight mark. -/
theorem split_ends (off : ¬W.Meets (!k)) (eq : W.sides k = W.tally WalkData.marks)
    (i : I) :
    W.kind i = k ∧ (W.join (i,true) = (i,true) ↔ ¬W.join (i,false) = (i,false)) ∧
    (∀ t, W.join (i,t) ≠ (i,t) → W.mark (W.node (i,t))) := by
  obtain ⟨s,e,_⟩ := W.split_rows o sp off eq i
  refine ⟨s,?_,fun t h => ?_⟩
  · rw [W.join_eq,W.join_eq]
    change W.gap i ↔ ¬W.gap (W.next.symm i)
    constructor
    · intro g prev
      have side : W.kind (W.next.symm i) = k := by rw [← o.shore,Equiv.apply_symm_apply,s]
      have t := sp _ prev side
      rw [Equiv.apply_symm_apply] at t
      exact t.2 g
    exact fun n => e.resolve_right fun m => n ((W.split_cost o sp).2 eq _ m).1
  exact (W.split_rows o sp off eq _).2.1.resolve_left (mt (W.join_eq _).mpr h)

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/TreeDifferences.lean
-- import hoisted: import PolygonDissection.Research.CornerDeletion.CornerBudget
-- import hoisted: import PolygonDissection.Research.RowGraph.Matching

/-! # Edge prescriptions on a tree component

On a tree any prescribed differences are realized by a vertex
potential. Restriction gives the same property for every subset of
edges. In particular a marked edge cannot be alone in a loop or
belong to a support with no leaf.
-/
namespace PolygonDissection.Research.RowGraph
open ReducedIncidence LeafVDComponent LeafTreeSupport CornerDeletion Finset
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} [Finite V] [Finite E] (u v : E → V) (r : V)

/-- Rank zero is equivalent to arbitrary differences on one component.
The values on all other components can be ignored. -/
theorem tree_iff_potential (k : Type*) [Field k] :
    rank u v r = 0 ↔ ∀ w : E → k, ∃ p : V → k,
      ∀ e, Connected u v r (u e) → p (v e) - p (u e) = w e := by
  letI := Fintype.ofFinite (CV u v r)
  letI := Fintype.ofFinite (CE u v r)
  let b := base u v r
  let A := potential (K := k) b (src u v r) (dst u v r)
  have inj : Function.Injective A := potential_injective _ _ _ (connected u v r)
  have card := root_card b
  rw [rank_zero_iff]
  constructor
  · intro tree w
    have dim : Module.finrank k ({x // x ≠ b} → k) =
        Module.finrank k (CE u v r → k) := by
      rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card]
      omega
    obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
      (fun e => w e.val)
    refine ⟨Function.extend Subtype.val (extendZero b f) 0,fun e he => ?_⟩
    let z : CE u v r := ⟨e,he⟩
    change Function.extend _ _ _ (dst u v r z).val - Function.extend _ _ _ (src u v r z).val = _
    rw [Subtype.val_injective.extend_apply,Subtype.val_injective.extend_apply]
    exact congrFun hf z
  intro h
  have onto : Function.Surjective A := by
    intro w
    obtain ⟨p,hp⟩ := h (Function.extend Subtype.val w 0)
    let f (x : {x // x ≠ b}) := p x.val.val - p b.val
    have zero (x) : extendZero b f x = p x.val - p b.val := by
      by_cases t : x = b
      · rw [t,extendZero_root,sub_self]
      exact extendZero_nonroot b f ⟨x,t⟩
    refine ⟨f,?_⟩
    funext e
    change extendZero b f (dst u v r e) - extendZero b f (src u v r e) = _
    rw [zero,zero,sub_sub_sub_cancel_right]
    exact (hp _ e.property).trans (Subtype.val_injective.extend_apply _ _ e)
  have dim := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,LinearMap.ker_eq_bot.mpr inj,finrank_top,finrank_bot,
    Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card] at dim
  omega

/-- Deleting edges (even all the parallel copies except one) preserves
rank zero at the given root. -/
theorem subtree {J : Type*} [Finite J] (tree : rank u v r = 0)
    (g : J → E) (inj : Function.Injective g) : rank (u ∘ g) (v ∘ g) r = 0 := by
  apply (tree_iff_potential _ _ _ Bit).mpr
  intro w
  obtain ⟨p,hp⟩ := (tree_iff_potential u v r Bit).mp tree (Function.extend g w 0)
  refine ⟨p,fun e he => (hp (g e) ?_).trans (inj.extend_apply _ _ e)⟩
  refine Relation.ReflTransGen.mono ?_ _ _ he
  rintro a b ⟨j,d⟩
  exact ⟨g j,d⟩

/-- Any selected edge incident to the root witnesses a nonempty
subforest. It has a leaf even when the ambient tree has many more
edges at that vertex. -/
theorem subtree_leaf (tree : rank u v r = 0) (take : E → Prop)
    (hit : ∃ i, take i ∧ incident u v r i) :
    ∃ x e, Connected u v r x ∧ take e ∧ incident u v x e ∧
      ∀ i, take i → incident u v x i → i = e := by
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite {i // take i}
  let a : {i // take i} → V := u ∘ Subtype.val
  let b : {i // take i} → V := v ∘ Subtype.val
  have z : rank a b r = 0 := subtree u v r tree _ Subtype.val_injective
  have leaf : ∃ x ∈ component a b r, degree a b x < 2 := by
    by_contra! all
    have h := chi_nonpos_of_min_degree a b r all
    rw [chi_component,z] at h
    norm_num at h
  obtain ⟨x,hx,low⟩ := leaf
  rw [mem_component] at hx
  have has : ∃ e, incident a b x e := by
    cases hx with
    | refl =>
      obtain ⟨i,hi,t⟩ := hit
      exact ⟨⟨i,hi⟩,t⟩
    | tail _ last =>
      obtain ⟨i,h|h⟩ := last
      · exact ⟨i,.inr h.2⟩
      exact ⟨i,.inl h.1⟩
  obtain ⟨e,he⟩ := has
  have pos := degree_pos a b he
  have one : degree a b x = 1 := by omega
  refine ⟨x,e.val,?_,e.property,he,fun i hi inc => congrArg Subtype.val
    (degree_one_unique a b one (e := ⟨i,hi⟩) inc he)⟩
  exact Relation.ReflTransGen.mono (fun _ _ ⟨i,t⟩ => ⟨i.val,t⟩) _ _ hx

/-- The unit prescription at one edge gives a cut with exactly that
edge across it. It stays inside the chosen tree. -/
theorem single_cut [Fintype V] (e : E) (tree : rank u v (u e) = 0) :
    ∃ S ⊆ component u v (u e), u e ∈ S ∧ v e ∉ S ∧ ∀ i, i ≠ e → (u i ∈ S ↔ v i ∈ S) := by
  obtain ⟨p,hp⟩ := (tree_iff_potential u v (u e) Bit).mp tree
    (fun i => if i = e then 1 else 0)
  let S := (component u v (u e)).filter fun x => p x = p (u e)
  refine ⟨S,filter_subset ..,mem_filter.mpr ⟨(mem_component ..).mpr .refl,rfl⟩,?_,?_⟩
  · intro h
    have a := hp e .refl
    rw [if_pos rfl,(mem_filter.mp h).2,sub_self] at a
    exact zero_ne_one a
  intro i ne
  simp only [S,mem_filter,mem_component,← edge_connected_iff]
  apply and_congr_right
  intro h
  rw [sub_eq_zero.mp ((hp i h).trans (if_neg ne))]

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/BoundaryParityTrace.lean
-- import hoisted: import PolygonDissection.CellOrientation
-- import hoisted: import PolygonDissection.FiniteClosedCover

open Set
namespace PolygonDissection.BoundaryParityTrace
open RegularClosedFromSectors

/-- The weak two-side interface already supplies a preconnected local
interior at every boundary point of a closed regular region. No global
connectedness of its interior is needed. -/
theorem local_interior_preconnected {X : Type*} [TopologicalSpace X]
    (P U A B : Set X) (hP : IsClosed P)
    (hreg : closure (interior P) = P)
    {p : X} (hp : p ∈ frontier P) (hU : IsOpen U) (hpU : p ∈ U)
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hsides : U \ frontier P = A ∪ B) :
    IsPreconnected (U ∩ interior P) ∧ (U ∩ interior P).Nonempty := by
  have hpP : p ∈ P := by
    rw [hP.frontier_eq] at hp
    exact hp.1
  have hpcl : p ∈ closure (interior P) := by rw [hreg]; exact hpP
  obtain ⟨x,hxU,hxI⟩ := mem_closure_iff.mp hpcl U hU hpU
  have hsubA : A ⊆ U \ frontier P := by rw [hsides]; exact subset_union_left
  have hsubB : B ⊆ U \ frontier P := by rw [hsides]; exact subset_union_right
  have hside (y : X) (hy : y ∈ U ∩ interior P) : y ∈ A ∪ B := by
    rw [← hsides]
    exact ⟨hy.1,fun hf => by rw [hP.frontier_eq] at hf; exact hf.2 hy.2⟩
  refine ⟨?_,⟨x,hxU,hxI⟩⟩
  rcases CellOrientation.two_side_choice P U A B p hP hreg hU hpU hp hA hB hsides with
    ⟨ha,hb⟩ | ⟨hb,ha⟩
  · have he : U ∩ interior P = A := by
      ext y
      constructor
      · intro hy
        rcases hside y hy with h | h
        · exact h
        · exact False.elim (hb h (interior_subset hy.2))
      · intro hy
        exact ⟨(hsubA hy).1,ha hy⟩
    rw [he]
    exact hA
  · have he : U ∩ interior P = B := by
      ext y
      constructor
      · intro hy
        rcases hside y hy with h | h
        · exact False.elim (ha h (interior_subset hy.2))
        · exact h
      · intro hy
        exact ⟨(hsubB hy).1,hb hy⟩
    rw [he]
    exact hB

/-- A finite-valued function constant on preconnected subsets of a
region's interior has one boundary trace value. The output gives open
neighborhoods on the original space, rather than a new boundary function.
This is the interface needed for the ray-parity bit. -/
theorem constant_boundary_trace {X L : Type*} [TopologicalSpace X] [Finite L]
    (P : Set X) (f : X → L) (hP : IsClosed P)
    (hreg : closure (interior P) = P)
    (hconn : IsPreconnected (frontier P)) (hne : (frontier P).Nonempty)
    (hlocal : ∀ p ∈ frontier P, ∃ U A B : Set X,
      IsOpen U ∧ p ∈ U ∧ IsPreconnected A ∧ IsPreconnected B ∧
      U \ frontier P = A ∪ B)
    (hf : ∀ S : Set X, S ⊆ interior P → IsPreconnected S →
      ∀ x ∈ S, ∀ y ∈ S, f x = f y) :
    ∃ l : L, ∀ p ∈ frontier P, ∃ U : Set X,
      IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U ∩ interior P, f x = l := by
  let E : L → Set X := fun l => closure {x | x ∈ interior P ∧ f x = l}
  have localValue (p : X) (hp : p ∈ frontier P) :
      ∃ U : Set X, ∃ l : L, IsOpen U ∧ p ∈ U ∧
        ∀ x ∈ U ∩ interior P, f x = l := by
    obtain ⟨U,A,B,hU,hpU,hA,hB,hs⟩ := hlocal p hp
    obtain ⟨hpre,x,hx⟩ :=
      local_interior_preconnected P U A B hP hreg hp hU hpU hA hB hs
    exact ⟨U,f x,hU,hpU,fun y hy => hf _ inter_subset_right hpre y hy x hx⟩
  have localClosure (p : X) (hp : p ∈ frontier P) (U : Set X) (l : L)
      (hU : IsOpen U) (hpU : p ∈ U)
      (hl : ∀ x ∈ U ∩ interior P, f x = l) (k : L) :
      p ∈ E k ↔ k = l := by
    constructor
    · intro hk
      obtain ⟨x,hxU,hx⟩ := mem_closure_iff.mp hk U hU hpU
      exact hx.2.symm.trans (hl x ⟨hxU,hx.1⟩)
    · rintro rfl
      apply mem_closure_iff.mpr
      intro V hV hpV
      have hpP : p ∈ P := by rw [hP.frontier_eq] at hp; exact hp.1
      have hpcl : p ∈ closure (interior P) := by rw [hreg]; exact hpP
      obtain ⟨x,hx,hxI⟩ := mem_closure_iff.mp hpcl (V ∩ U) (hV.inter hU) ⟨hpV,hpU⟩
      exact ⟨x,hx.1,hxI,hl x ⟨hx.2,hxI⟩⟩
  have hcover : frontier P ⊆ ⋃ l, E l := by
    intro p hp
    obtain ⟨U,l,hU,hpU,hl⟩ := localValue p hp
    exact mem_iUnion.mpr ⟨l,(localClosure p hp U l hU hpU hl l).mpr rfl⟩
  have hcompat (i j : L) (p : X) (hp : p ∈ frontier P)
      (hi : p ∈ E i) (hj : p ∈ E j) : i = j := by
    obtain ⟨U,l,hU,hpU,hl⟩ := localValue p hp
    exact ((localClosure p hp U l hU hpU hl i).mp hi).trans
      ((localClosure p hp U l hU hpU hl j).mp hj).symm
  obtain ⟨l,hall,_⟩ := FiniteClosedCover.unique_cover (frontier P) E hconn hne
    (fun _ => isClosed_closure) hcover hcompat
  refine ⟨l,?_⟩
  intro p hp
  obtain ⟨U,k,hU,hpU,hk⟩ := localValue p hp
  have he : l = k := (localClosure p hp U k hU hpU hk l).mp (hall hp)
  exact ⟨U,hU,hpU,fun x hx => (hk x hx).trans he.symm⟩

end PolygonDissection.BoundaryParityTrace

end

section
-- Source: PolygonDissection/CornerOrientation.lean
-- import hoisted: import PolygonDissection.CellOrientation

open Set
namespace PolygonDissection.CornerOrientation
open AffineSectorTransport LocalPolygonGeometry GeometricSubdivision CellOrientation
open LineBoundaryTransport

noncomputable section

/-- Pure Boolean part of the corner comparison. Keep the decision
procedure separate from the geometric hypotheses. -/
theorem same_bit_of_sign (l m c q : Bool)
    (hl : (if l then c = true else ¬ (c = true)) ↔ q = true)
    (hm : (if m then c = true else ¬ (c = true)) ↔ q = true) :
    l = m := by
  cases l <;> cases m <;> cases c <;> cases q <;> simp_all

/-- Compare the two raw edge bits against one and the same side of a
local corner chart. A closure witness supplies a point in each germ
neighborhood; no uniform germ radius or angular coordinate is needed. -/
theorem bits_agree_of_probe (P : Set Plane) (F : Plane ≃ₜ Plane)
    (A : Set Plane) (a p b x y : Plane) (l m : Bool) (q : Bool)
    (hxy : x ∈ closure A ∧ y ∈ closure A)
    (hP : ∀ z ∈ A, F z ∈ interior P ↔ q = true)
    (hL : ∀ z ∈ A,
      0 < signedLine a p (F z) ↔ 0 < signedLine p b (F z))
    (hpos : ∀ z ∈ A, signedLine a p (F z) ≠ 0 ∧ signedLine p b (F z) ≠ 0)
    (hconst : ∃ c : Bool, ∀ z ∈ A, 0 < signedLine a p (F z) ↔ c = true)
    (hl : SideAt P a p (F x) l) (hm : SideAt P p b (F y) m) : l = m := by
  obtain ⟨c,hc⟩ := hconst
  obtain ⟨U,hU,hx,hUside⟩ := hl
  obtain ⟨W,hW,hy,hWside⟩ := hm
  obtain ⟨z,hzU,hzA⟩ := mem_closure_iff.mp hxy.1 (F ⁻¹' U)
    (F.isOpen_preimage.mpr hU) hx
  obtain ⟨w,hwW,hwA⟩ := mem_closure_iff.mp hxy.2 (F ⁻¹' W)
    (F.isOpen_preimage.mpr hW) hy
  have hz := (hUside (F z) hzU).symm.trans (hP z hzA)
  have hw := (hWside (F w) hwW).symm.trans (hP w hwA)
  have hpz := hc z hzA
  have hpw := (hL w hwA).symm.trans (hc w hwA)
  have hnz := (hpos z hzA).1
  have hnw := (hpos w hwA).2
  have hnz' : signedLine a p (F z) < 0 ↔ ¬ (0 < signedLine a p (F z)) :=
    ⟨fun h => not_lt_of_ge h.le,fun h => lt_of_le_of_ne (le_of_not_gt h) hnz⟩
  have hnw' : signedLine p b (F w) < 0 ↔ ¬ (0 < signedLine p b (F w)) :=
    ⟨fun h => not_lt_of_ge h.le,fun h => lt_of_le_of_ne (le_of_not_gt h) hnw⟩
  have hleft : (if l then c = true else ¬ (c = true)) ↔ q = true := by
    cases l
    · exact ((not_congr hpz).symm.trans hnz'.symm).trans hz
    · exact hpz.symm.trans hz
  have hright : (if m then c = true else ¬ (c = true)) ↔ q = true := by
    cases m
    · exact ((not_congr hpw).symm.trans hnw'.symm).trans hw
    · exact hpw.symm.trans hw
  exact same_bit_of_sign l m c q hleft hright

/-- A normalized independent corner has one common probe quadrant. -/
theorem independent_corner_bits (P : Set Plane) (a p b : Plane)
    (hc : IsClosed P) (hreg : closure (interior P) = P)
    (hp : p ∈ frontier P)
    (hd : det (b.1-p.1,b.2-p.2) (a.1-p.1,a.2-p.2) ≠ 0)
    (l m : Bool)
    (hl : ∀ t : ℝ, 0 < t → t < 1 → SideAt P a p (edgePoint a p t) l)
    (hm : ∀ t : ℝ, 0 < t → t < 1 → SideAt P p b (edgePoint p b t) m)
    (N : Set Plane) (hN : IsOpen N) (hpN : p ∈ N)
    (hboundary : N ∩ frontier P = N ∩ (edgeSet p a ∪ edgeSet p b)) :
    l = m := by
  let u : Plane := (b.1-p.1,b.2-p.2)
  let v : Plane := (a.1-p.1,a.2-p.2)
  let F := chart p u v hd
  have hF0 : F 0 = p := by ext <;> simp [F,chart,affine]
  have hF1 : F (1,0) = b := by ext <;> simp [F,chart,affine,u]
  have hF2 : F (0,1) = a := by ext <;> simp [F,chart,affine,v]
  have hopen : IsOpen (F ⁻¹' N) := F.isOpen_preimage.mpr hN
  have hzero : (0 : Plane) ∈ F ⁻¹' N := by
    change F 0 ∈ N
    rwa [hF0]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let r := min ε 1
  have hr : 0 < r := lt_min hε zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  have hbox : LocalSectors.box r ⊆ F ⁻¹' N := by
    rw [box_eq_ball]
    exact (Metric.ball_subset_ball (min_le_left ε 1)).trans hball
  have himage : F '' (edgeSet (0,0) (1,0) ∪ edgeSet (0,0) (0,1)) =
      edgeSet p a ∪ edgeSet p b := by
    rw [image_union]
    change affine p u v '' edgeSet (0,0) (1,0) ∪
      affine p u v '' edgeSet (0,0) (0,1) = _
    rw [affine_image_edge,affine_image_edge]
    change edgeSet (F (0,0)) (F (1,0)) ∪ edgeSet (F (0,0)) (F (0,1)) = _
    rw [show F (0,0) = p from hF0,hF1,hF2,union_comm]
  have hnorm : LocalSectors.box r ∩ frontier (F ⁻¹' P) =
      LocalSectors.box r ∩ LocalSectors.rays := by
    rw [← standard_segments_in_box hr hr1,← F.preimage_frontier]
    ext z
    apply and_congr_right
    intro hz
    have hzN : F z ∈ N := hbox hz
    have he := Set.ext_iff.mp hboundary (F z)
    rw [← himage] at he
    simpa only [mem_inter_iff,hzN,true_and,mem_preimage,F.injective.mem_set_image] using he
  have hreg' : closure (interior (F ⁻¹' P)) = F ⁻¹' P := by
    rw [← F.preimage_interior,← F.preimage_closure,hreg]
  have hp' : (0 : Plane) ∈ frontier (F ⁻¹' P) := by
    rw [← F.preimage_frontier]
    change F 0 ∈ frontier P
    rwa [hF0]
  let A := LocalSectors.inner r
  obtain ⟨q,hq⟩ : ∃ q : Bool, ∀ z ∈ A, F z ∈ interior P ↔ q = true := by
    rcases corner_interior_choice (F ⁻¹' P) hr (hc.preimage F.continuous) hreg' hp' hnorm with h | h
    · refine ⟨true,?_⟩
      intro z hz
      have hsub : z ∈ LocalSectors.box r :=
        ⟨⟨by linarith [hz.1.1],hz.1.2⟩,⟨by linarith [hz.2.1],hz.2.2⟩⟩
      have he := h z hsub
      rw [← F.preimage_interior] at he
      exact (show F z ∈ interior P ↔ z ∈ A from he).trans (by simp [hz])
    · refine ⟨false,?_⟩
      intro z hz
      have hsub : z ∈ LocalSectors.box r :=
        ⟨⟨by linarith [hz.1.1],hz.1.2⟩,⟨by linarith [hz.2.1],hz.2.2⟩⟩
      have he := h z hsub
      rw [← F.preimage_interior] at he
      have hn : z ∉ LocalSectors.outer r := fun ho =>
        Set.disjoint_left.mp (LocalSectors.sides_disjoint r) hz ho
      exact (show F z ∈ interior P ↔ z ∈ LocalSectors.outer r from he).trans (by simp [hn])
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hδr : δ < r := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := lt_of_lt_of_le hδr hr1
  have hx : ((0,δ) : Plane) ∈ closure A := by
    apply LocalSectors.rays_in_inner_closure hr
    refine ⟨?_,Or.inl ⟨rfl,hδ.le⟩⟩
    constructor <;> constructor <;> dsimp <;> linarith
  have hy : ((δ,0) : Plane) ∈ closure A := by
    apply LocalSectors.rays_in_inner_closure hr
    refine ⟨?_,Or.inr ⟨rfl,hδ.le⟩⟩
    constructor <;> constructor <;> dsimp <;> linarith
  have hFx : F (0,δ) = edgePoint a p (1-δ) := by
    apply Prod.ext <;> dsimp [F,chart,affine,u,v,edgePoint] <;> ring
  have hFy : F (δ,0) = edgePoint p b δ := by
    apply Prod.ext <;> dsimp [F,chart,affine,u,v,edgePoint] <;> ring
  have hL (z : Plane) : signedLine a p (F z) = det u v * z.1 := by
    dsimp [F,chart,affine,signedLine,det,u,v]
    ring
  have hM (z : Plane) : signedLine p b (F z) = det u v * z.2 := by
    dsimp [F,chart,affine,signedLine,det,u,v]
    ring
  apply bits_agree_of_probe P F A a p b (0,δ) (δ,0) l m q ⟨hx,hy⟩ hq
  · intro z hz
    rw [hL,hM,mul_pos_iff_of_pos_right hz.1.1,mul_pos_iff_of_pos_right hz.2.1]
  · intro z hz
    rw [hL,hM]
    exact ⟨mul_ne_zero hd (ne_of_gt hz.1.1),mul_ne_zero hd (ne_of_gt hz.2.1)⟩
  · by_cases h : 0 < det u v
    · exact ⟨true,fun z hz => by rw [hL,mul_pos_iff_of_pos_right hz.1.1]; simp [h]⟩
    · exact ⟨false,fun z hz => by rw [hL,mul_pos_iff_of_pos_right hz.1.1]; simp [h]⟩
  · rw [hFx]
    exact hl (1-δ) (sub_pos.mpr hδ1) (by linarith)
  · rw [hFy]
    exact hm δ hδ hδ1


/-- The flat case uses the same upper rectangle to test the two rays.
The opposite-ray condition follows from their nonintersection, not
from an assumption excluding flat vertices. -/
theorem flat_corner_bits (P : Set Plane) (a p b : Plane)
    (hpa : a ≠ p) (hpb : b ≠ p)
    (hinter : edgeSet p a ∩ edgeSet p b ⊆ {p})
    (hc : IsClosed P) (hreg : closure (interior P) = P)
    (hp : p ∈ frontier P)
    (hd0 : det (b.1-p.1,b.2-p.2) (a.1-p.1,a.2-p.2) = 0)
    (l m : Bool)
    (hl : ∀ t : ℝ, 0 < t → t < 1 → SideAt P a p (edgePoint a p t) l)
    (hm : ∀ t : ℝ, 0 < t → t < 1 → SideAt P p b (edgePoint p b t) m)
    (N : Set Plane) (hN : IsOpen N) (hpN : p ∈ N)
    (hboundary : N ∩ frontier P = N ∩ (edgeSet p a ∪ edgeSet p b)) :
    l = m := by
  let u : Plane := (b.1-p.1,b.2-p.2)
  let v : Plane := (a.1-p.1,a.2-p.2)
  let Ju : Plane := (-u.2,u.1)
  have hu : u ≠ 0 := by
    intro h
    apply hpb
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> dsimp [u] at hx hy <;> linarith
  let F := chart p u Ju (ne_of_gt (perpendicular_det_pos u hu))
  have hF0 : F (0,0) = p := by ext <;> simp [F,chart,affine]
  have hF1 : F (1,0) = b := by ext <;> simp [F,chart,affine,u]
  have hay : (F.symm a).2 = 0 := by
    change det u v / det u Ju = 0
    rw [hd0,zero_div]
  let s := (F.symm a).1
  have hFa : F (s,0) = a := by
    have he : (s,0) = F.symm a := Prod.ext rfl hay.symm
    rw [he,F.apply_symm_apply]
  have hs0 : s ≠ 0 := by
    intro hs
    apply hpa
    rw [← hFa,hs,hF0]
  have himage (c d : Plane) : F '' edgeSet c d = edgeSet (F c) (F d) :=
    affine_image_edge p u Ju c d
  have hs : s < 0 := by
    by_contra hn
    have hsp : 0 < s := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hs0)
    let t := min s 1 / 2
    have ht0 : 0 < t := by dsimp [t]; exact half_pos (lt_min hsp zero_lt_one)
    have hts : t < s := by
      have := min_le_left s 1
      dsimp [t]; linarith [lt_min hsp zero_lt_one]
    have ht1 : t < 1 := by
      have := min_le_right s 1
      dsimp [t]; linarith [lt_min hsp zero_lt_one]
    have hA : F (t,0) ∈ edgeSet p a := by
      rw [← hF0,← hFa,← himage]
      apply mem_image_of_mem
      rw [horizontal_segment 0 s hsp]
      exact ⟨⟨ht0.le,hts.le⟩,rfl⟩
    have hB : F (t,0) ∈ edgeSet p b := by
      rw [← hF0,← hF1,← himage]
      apply mem_image_of_mem
      rw [horizontal_segment 0 1 zero_lt_one]
      exact ⟨⟨ht0.le,ht1.le⟩,rfl⟩
    have he : F (t,0) = p := hinter ⟨hA,hB⟩
    have he0 : ((t,0) : Plane) = (0,0) := F.injective (he.trans hF0.symm)
    exact (ne_of_gt ht0) (congrArg Prod.fst he0)
  have hseg : F '' (Icc s 1 ×ˢ ({0} : Set ℝ)) = edgeSet p a ∪ edgeSet p b := by
    rw [← horizontal_split hs zero_lt_one,image_union,himage,himage,hFa,hF0,hF1]
    rw [edge_symmetric a p]
  have hopen : IsOpen (F ⁻¹' N) := F.isOpen_preimage.mpr hN
  have hzero : (0 : Plane) ∈ F ⁻¹' N := by
    change F (0,0) ∈ N
    rwa [hF0]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let r := min ε (min (-s) 1)
  have hr : 0 < r := lt_min hε (lt_min (neg_pos.mpr hs) zero_lt_one)
  have hrs : r ≤ -s := (min_le_right ε _).trans (min_le_left (-s) 1)
  have hr1 : r ≤ 1 := (min_le_right ε _).trans (min_le_right (-s) 1)
  have hbox : LocalSectors.box r ⊆ F ⁻¹' N := by
    rw [box_eq_ball]
    exact (Metric.ball_subset_ball (min_le_left ε _)).trans hball
  have hnorm : LocalSectors.box r ∩ frontier (F ⁻¹' P) =
      LocalSectors.box r ∩ {z : Plane | z.2 = 0} := by
    rw [← interval_in_box hrs hr1,← F.preimage_frontier]
    ext z
    apply and_congr_right
    intro hz
    have hn : F z ∈ N := hbox hz
    have he := Set.ext_iff.mp hboundary (F z)
    rw [← hseg] at he
    simpa only [mem_inter_iff,hn,true_and,mem_preimage,F.injective.mem_set_image] using he
  have hreg' : closure (interior (F ⁻¹' P)) = F ⁻¹' P := by
    rw [← F.preimage_interior,← F.preimage_closure,hreg]
  have hp' : (0 : Plane) ∈ frontier (F ⁻¹' P) := by
    rw [← F.preimage_frontier]
    change F (0,0) ∈ frontier P
    rwa [hF0]
  let A := Noncrossing.upper r
  obtain ⟨q,hq⟩ : ∃ q : Bool, ∀ z ∈ A, F z ∈ interior P ↔ q = true := by
    rcases straight_interior_choice (F ⁻¹' P) hr (hc.preimage F.continuous) hreg' hp' hnorm with h | h
    · refine ⟨true,?_⟩
      intro z hz
      have hsub : z ∈ LocalSectors.box r :=
        ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩
      have he := h z hsub
      rw [← F.preimage_interior] at he
      exact (show F z ∈ interior P ↔ 0 < z.2 from he).trans (by simp [hz.2.1])
    · refine ⟨false,?_⟩
      intro z hz
      have hsub : z ∈ LocalSectors.box r :=
        ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩
      have he := h z hsub
      rw [← F.preimage_interior] at he
      exact (show F z ∈ interior P ↔ z.2 < 0 from he).trans
        (by simp [not_lt_of_ge hz.2.1.le])
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hδr : δ < r := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := lt_of_lt_of_le hδr hr1
  have hδs : δ < -s := lt_of_lt_of_le hδr hrs
  have hcl : closure A = Icc (-r) r ×ˢ Icc 0 r := by
    change closure (Ioo (-r) r ×ˢ Ioo 0 r) = _
    rw [closure_prod_eq,closure_Ioo (show -r ≠ r by linarith),closure_Ioo (ne_of_lt hr)]
  have hx : ((-δ,0) : Plane) ∈ closure A := by
    rw [hcl]
    constructor <;> constructor <;> dsimp <;> linarith
  have hy : ((δ,0) : Plane) ∈ closure A := by
    rw [hcl]
    constructor <;> constructor <;> dsimp <;> linarith
  let t := 1 - δ/(-s)
  have ht0 : 0 < t := by
    dsimp [t]
    linarith [(div_lt_one (neg_pos.mpr hs)).mpr hδs]
  have ht1 : t < 1 := by
    dsimp [t]
    linarith [div_pos hδ (neg_pos.mpr hs)]
  have hFx : F (-δ,0) = edgePoint a p t := by
    rw [← hFa]
    apply Prod.ext <;> dsimp [F,chart,affine,u,Ju,edgePoint,t] <;>
      field_simp [ne_of_lt hs] <;> ring
  have hFy : F (δ,0) = edgePoint p b δ := by
    apply Prod.ext <;> dsimp [F,chart,affine,u,Ju,edgePoint] <;> ring
  have hD : 0 < det u Ju := perpendicular_det_pos u hu
  have hL (z : Plane) : signedLine a p (F z) = (-s)*det u Ju*z.2 := by
    rw [← hFa]
    dsimp [F,chart,affine,signedLine,det,u,Ju]
    ring
  have hM (z : Plane) : signedLine p b (F z) = det u Ju*z.2 := by
    dsimp [F,chart,affine,signedLine,det,u,Ju]
    ring
  have hsign (z : Plane) (hz : z ∈ A) :
      0 < signedLine a p (F z) ∧ 0 < signedLine p b (F z) := by
    rw [hL,hM]
    exact ⟨mul_pos (mul_pos (neg_pos.mpr hs) hD) hz.2.1,mul_pos hD hz.2.1⟩
  apply bits_agree_of_probe P F A a p b (-δ,0) (δ,0) l m q ⟨hx,hy⟩ hq
  · intro z hz
    exact iff_of_true (hsign z hz).1 (hsign z hz).2
  · intro z hz
    exact ⟨ne_of_gt (hsign z hz).1,ne_of_gt (hsign z hz).2⟩
  · exact ⟨true,fun z hz => iff_of_true (hsign z hz).1 rfl⟩
  · rw [hFx]
    exact hl t ht0 ht1
  · rw [hFy]
    exact hm δ hδ hδ1


/-- One side bit for the entire raw boundary, on the very same raw
witness used to define the finite cells. Includes the exterior. -/
theorem raw_face_side (P : Set Plane) {n : ℕ} (v : Fin n → Plane)
    (hn : 3 ≤ n) (hv : Function.Injective v)
    (hb : frontier P = ⋃ k, ProblemStatement.edge v k)
    (hs : ∀ k l, k ≠ l → ∀ x ∈ ProblemStatement.edge v k ∩ ProblemStatement.edge v l,
      (x = v k ∨ x = v (ProblemStatement.next k)) ∧
      (x = v l ∨ x = v (ProblemStatement.next l)))
    (hc : IsClosed P) (hreg : closure (interior P) = P) :
    ∃ l : Bool, ∀ k t, 0 < t → t < 1 →
      SideAt P (v k) (v (ProblemStatement.next k))
        (edgePoint (v k) (v (ProblemStatement.next k)) t) l := by
  classical
  let next := finRotate n
  have hraw : frontier P = ⋃ i, edgeSet (v i) (v (next i)) := by
    simpa only [next,SimplePolygonLocal.edgeSet_eq_segment,
      SimplePolygonLocal.rotate_eq_next,ProblemStatement.edge] using hb
  have hsimple : ∀ i j, i ≠ j →
      edgeSet (v i) (v (next i)) ∩ edgeSet (v j) (v (next j)) ⊆
        ({v i,v (next i)} : Set Plane) ∩ {v j,v (next j)} := by
    intro i j hij x hx
    have hh := hs i j hij x (by simpa only
      [next,SimplePolygonLocal.edgeSet_eq_segment,
       SimplePolygonLocal.rotate_eq_next,ProblemStatement.edge] using hx)
    simpa only [mem_inter_iff,mem_insert_iff,mem_singleton_iff,
      next,SimplePolygonLocal.rotate_eq_next] using hh
  have hex := raw_edge_side P v hn hv hb hs hc hreg
  choose bit hbit using hex
  have hb' (i : Fin n) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      SideAt P (v i) (v (next i)) (edgePoint (v i) (v (next i)) t) (bit i) := by
    simpa only [next,SimplePolygonLocal.rotate_eq_next] using hbit i t ht0 ht1
  have hprev (k : Fin n) : bit (next.symm k) = bit k := by
    obtain ⟨r,hr,hloc⟩ := local_boundary_at_vertex v hv next hsimple k
    have hbk : v (next k) ≠ v k := by
      intro h
      exact SimplePolygonLocal.next_ne_self hn k (by
        simpa only [next,SimplePolygonLocal.rotate_eq_next] using hv h)
    have hak : v (next.symm k) ≠ v k := by
      intro h
      have he := congrArg next (hv h)
      have heq : next k = k := by simpa using he.symm
      exact SimplePolygonLocal.next_ne_self hn k (by
        simpa only [next,SimplePolygonLocal.rotate_eq_next] using heq)
    have hab : v (next.symm k) ≠ v (next k) := by
      intro h
      have he := congrArg next (hv h)
      have heq : next (next k) = k := by simpa using he.symm
      exact SimplePolygonLocal.next_next_ne_self hn k (by
        simpa only [next,SimplePolygonLocal.rotate_eq_next] using heq)
    have hkj : k ≠ next.symm k := fun h => hak (congrArg v h.symm)
    have hinter : edgeSet (v k) (v (next.symm k)) ∩
        edgeSet (v k) (v (next k)) ⊆ {v k} := by
      intro x hx
      have hleft : x ∈ edgeSet (v (next.symm k)) (v k) := by
        rw [edge_symmetric]
        exact hx.1
      have hh := hsimple k (next.symm k) hkj ⟨hx.2,by simpa using hleft⟩
      simp only [mem_inter_iff,mem_insert_iff,mem_singleton_iff,next.apply_symm_apply] at hh
      rcases hh.1 with he | he
      · exact he
      rcases hh.2 with ha | ha
      · exact False.elim (hab (ha.symm.trans he))
      · exact ha
    let N := Metric.ball (v k) r
    have hpN : v k ∈ N := Metric.mem_ball_self hr
    have hN : IsOpen N := Metric.isOpen_ball
    have hp : v k ∈ frontier P := by
      rw [hraw]
      exact mem_iUnion.mpr ⟨k,0,⟨le_refl 0,zero_le_one⟩,by simp [edgePoint]⟩
    have hline : N ∩ frontier P =
        N ∩ (edgeSet (v k) (v (next.symm k)) ∪ edgeSet (v k) (v (next k))) := by
      ext x
      apply and_congr_right
      intro hx
      rw [hraw,hloc x hx,edge_symmetric (v (next.symm k)) (v k),union_comm]
    have hleft (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
        SideAt P (v (next.symm k)) (v k)
          (edgePoint (v (next.symm k)) (v k) t) (bit (next.symm k)) := by
      simpa only [next.apply_symm_apply] using hb' (next.symm k) t ht0 ht1
    by_cases hd : det ((v (next k)).1-(v k).1,(v (next k)).2-(v k).2)
        ((v (next.symm k)).1-(v k).1,(v (next.symm k)).2-(v k).2) = 0
    · exact flat_corner_bits P _ _ _ hak hbk hinter hc hreg hp hd _ _
        hleft (hb' k) N hN hpN hline
    · exact independent_corner_bits P _ _ _ hc hreg hp hd _ _
        hleft (hb' k) N hN hpN hline
  have hstep (k : Fin n) : bit k = bit (ProblemStatement.next k) := by
    have he := hprev (next k)
    rw [next.symm_apply_apply] at he
    simpa only [next,SimplePolygonLocal.rotate_eq_next] using he
  have h0n : 0 < n := by omega
  let seed : Fin n := ⟨0,h0n⟩
  have hall := CellFaceOrder.raw_closed_all (fun k => bit k = bit seed)
    seed rfl (fun k hk => (hstep k).symm.trans hk)
  refine ⟨bit seed,?_⟩
  intro k t ht0 ht1
  rw [← hall k]
  exact hbit k t ht0 ht1

end
end PolygonDissection.CornerOrientation
end

section
-- Source: PolygonDissection/RayParityGeometry.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.RayParityAlgebra
-- import hoisted: import PolygonDissection.LocalRotationCover
-- import hoisted: import Mathlib.Tactic.FunProp

/-! Local constancy in continuous sheared coordinates.
An edge is numbered from its smaller horizontal coordinate to its larger
one. The ordinate of its supporting line is evaluated at the query's
horizontal coordinate; no physical change of polygon coordinates is made. -/

open Set
open scoped BigOperators
namespace PolygonDissection.RayParityGeometry
open RayParityAlgebra
noncomputable section

def bit (P : Prop) : ZMod 2 := by
  classical
  exact if P then 1 else 0

def height (a b c d t : ℝ) : ℝ := c + (d-c)*(t-a)/(b-a)

theorem height_left (a b c d : ℝ) : height a b c d a = c := by
  simp [height]

theorem height_right (a b c d : ℝ) (h : a < b) :
    height a b c d b = d := by
  have hn : b-a ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  unfold height
  field_simp [hn] <;> try ring

theorem continuous_height (a b c d : ℝ) : Continuous (height a b c d) := by
  unfold height
  fun_prop

/-- A step can change locally only at its threshold. -/
theorem step_neighborhood {X : Type*} [TopologicalSpace X]
    (x : X → ℝ) (hx : Continuous x) (p : X) (a : ℝ) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ z ∈ U, bit (a ≤ x z) ≠ bit (a ≤ x p) → x p = a := by
  by_cases h : x p = a
  · exact ⟨univ,isOpen_univ,mem_univ _,fun _ _ _ => h⟩
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · refine ⟨{z | x z < a},isOpen_lt hx continuous_const,hlt,?_⟩
      intro z hz hn
      change x z < a at hz
      exact False.elim (hn (by simp [bit,not_le_of_gt hz,not_le_of_gt hlt]))
    · refine ⟨{z | a < x z},isOpen_lt continuous_const hx,hgt,?_⟩
      intro z hz hn
      change a < x z at hz
      exact False.elim (hn (by simp [bit,le_of_lt hz,le_of_lt hgt]))

/-- For one edge choose a locally fixed sign. Outside its closed
projection both endpoint steps agree, so the contribution is zero.
Inside the projection the off-edge condition makes its sign locally
constant. At either threshold the sign is the vertex's ordinate bit. -/
theorem edge_neighborhood {X : Type*} [TopologicalSpace X]
    (x y : X → ℝ) (hx : Continuous x) (hy : Continuous y) (p : X)
    (a b c d : ℝ) (hab : a < b)
    (hoff : a ≤ x p → x p ≤ b → y p ≠ height a b c d (x p)) :
    ∃ U : Set X, ∃ k : ZMod 2, IsOpen U ∧ p ∈ U ∧
      (∀ z ∈ U,
        bit (y z < height a b c d (x z)) *
          (bit (b ≤ x z) - bit (a ≤ x z)) =
        k * (bit (b ≤ x z) - bit (a ≤ x z))) ∧
      (x p = a → k = bit (y p < c)) ∧
      (x p = b → k = bit (y p < d)) := by
  by_cases hleft : x p < a
  · refine ⟨{z | x z < a},0,isOpen_lt hx continuous_const,hleft,?_,?_,?_⟩
    · intro z hz
      change x z < a at hz
      have hz' : x z < b := lt_trans hz hab
      simp [bit,not_le_of_gt hz,not_le_of_gt hz']
    · intro h; linarith
    · intro h; linarith
  by_cases hright : b < x p
  · refine ⟨{z | b < x z},0,isOpen_lt continuous_const hx,hright,?_,?_,?_⟩
    · intro z hz
      change b < x z at hz
      have hz' : a < x z := lt_trans hab hz
      simp [bit,le_of_lt hz,le_of_lt hz']
    · intro h; linarith
    · intro h; linarith
  let H := fun z => height a b c d (x z)
  have hH : Continuous H := (continuous_height a b c d).comp hx
  have hn : y p ≠ H p := hoff (le_of_not_gt hleft) (le_of_not_gt hright)
  let k := bit (y p < H p)
  have hleftBit (h : x p = a) : k = bit (y p < c) := by
    dsimp [k,H]
    rw [h,height_left]
  have hrightBit (h : x p = b) : k = bit (y p < d) := by
    dsimp [k,H]
    rw [h,height_right a b c d hab]
  rcases lt_or_gt_of_ne hn with hl | hr
  · refine ⟨{z | y z < H z},k,isOpen_lt hy hH,hl,?_,hleftBit,hrightBit⟩
    intro z hz
    change y z < H z at hz
    change bit (y z < H z) * _ = k * _
    simp [k,bit,hl,hz]
  · refine ⟨{z | H z < y z},k,isOpen_lt hH hy,hr,?_,hleftBit,hrightBit⟩
    intro z hz
    change H z < y z at hz
    change bit (y z < H z) * _ = k * _
    simp [k,bit,not_lt_of_gt hr,not_lt_of_gt hz]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

def value {X : Type*} (x y : X → ℝ) (A B : V → ℝ)
    (u v : E → V) (w : E → ZMod 2) (z : X) : ZMod 2 :=
  ∑ e, w e * (bit (y z < height (A (u e)) (A (v e)) (B (u e)) (B (v e)) (x z)) *
    (bit (A (v e) ≤ x z) - bit (A (u e) ≤ x z)))

/-- Actual finite-neighborhood assembly, allowing coincident horizontal
coordinates of arbitrarily many vertices. The off-edge test is precisely
the closed-projection interpolation test for a straight segment. -/
theorem value_locally_constant {X : Type*} [TopologicalSpace X]
    (x y : X → ℝ) (hx : Continuous x) (hy : Continuous y)
    (A B : V → ℝ) (u v : E → V) (w : E → ZMod 2)
    (horder : ∀ e, A (u e) < A (v e))
    (heven : ∀ a, incidence u v w a = 0) (p : X)
    (hoff : ∀ e, A (u e) ≤ x p → x p ≤ A (v e) →
      y p ≠ height (A (u e)) (A (v e)) (B (u e)) (B (v e)) (x p)) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ z ∈ U, value x y A B u v w z = value x y A B u v w p := by
  classical
  choose U hU hpU hstep using fun a : V => step_neighborhood x hx p (A a)
  choose W k hW hpW hedge hu hv using fun e : E =>
    edge_neighborhood x y hx hy p _ _ _ _ (horder e) (hoff e)
  let N := (⋂ a, U a) ∩ (⋂ e, W e)
  have hN : IsOpen N :=
    (isOpen_iInter_of_finite hU).inter (isOpen_iInter_of_finite hW)
  have hpN : p ∈ N := ⟨mem_iInter.mpr hpU,mem_iInter.mpr hpW⟩
  refine ⟨N,hN,hpN,?_⟩
  intro z hz
  let L (z : X) (a : V) := bit (A a ≤ x z)
  let g (a : V) := bit (y p < B a)
  have hval (z : X) (hz : z ∈ N) :
      value x y A B u v w z = ∑ e, w e * k e * (L z (v e) - L z (u e)) := by
    unfold value
    apply Finset.sum_congr rfl
    intro e _
    rw [hedge e z (mem_iInter.mp hz.2 e), ← mul_assoc]
  rw [hval z hz,hval p hpN]
  apply local_value_eq u v w k (L p) (L z) g heven
  · intro e h
    exact hu e (hstep (u e) z (mem_iInter.mp hz.1 (u e)) h)
  · intro e h
    exact hv e (hstep (v e) z (mem_iInter.mp hz.1 (v e)) h)

/-- A single edge changes the parity under a transverse crossing.
All other edges are off the crossing point; no generic-position condition
on the horizontal coordinates of their endpoints is required. -/
theorem value_cross {X : Type*} [TopologicalSpace X] [DecidableEq E]
    (x y : X → ℝ) (hx : Continuous x) (hy : Continuous y)
    (A B : V → ℝ) (u v : E → V) (w : E → ZMod 2)
    (horder : ∀ e, A (u e) < A (v e)) (p : X) (e : E)
    (ha : A (u e) < x p) (hb : x p < A (v e))
    (hp : y p = height (A (u e)) (A (v e)) (B (u e)) (B (v e)) (x p))
    (hoff : ∀ f, f ≠ e → A (u f) ≤ x p → x p ≤ A (v f) →
      y p ≠ height (A (u f)) (A (v f)) (B (u f)) (B (v f)) (x p)) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ z₁ ∈ U, ∀ z₂ ∈ U, x z₁ = x p → x z₂ = x p →
        y z₁ < y p → y p < y z₂ →
        value x y A B u v w z₁ - value x y A B u v w z₂ = w e := by
  classical
  choose W k hW hpW hedge hleft hright using fun f : {f : E // f ≠ e} =>
    edge_neighborhood x y hx hy p
      (A (u f.val)) (A (v f.val)) (B (u f.val)) (B (v f.val))
      (horder f.val) (hoff f.val f.property)
  let U := ⋂ f, W f
  refine ⟨U,isOpen_iInter_of_finite hW,mem_iInter.mpr hpW,?_⟩
  intro z₁ hz₁ z₂ hz₂ hx₁ hx₂ hy₁ hy₂
  let T (z : X) (f : E) : ZMod 2 :=
    w f * (bit (y z < height (A (u f)) (A (v f)) (B (u f)) (B (v f)) (x z)) *
      (bit (A (v f) ≤ x z) - bit (A (u f) ≤ x z)))
  change (∑ f, T z₁ f) - (∑ f, T z₂ f) = w e
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
  · have hn : (-1 : ZMod 2) = 1 := by decide
    have hy₁' : y z₁ < height (A (u e)) (A (v e)) (B (u e)) (B (v e)) (x p) :=
      hy₁.trans_eq hp
    have hy₂' : ¬ y z₂ < height (A (u e)) (A (v e)) (B (u e)) (B (v e)) (x p) :=
      not_lt_of_gt (hp.symm.trans_lt hy₂)
    simp [T,hx₁,hx₂,bit,hy₁',hy₂',le_of_lt ha,not_le_of_gt hb,hn]
  · intro f _ hf
    let j : {f : E // f ≠ e} := ⟨f,hf⟩
    have h₁ := hedge j z₁ (mem_iInter.mp hz₁ j)
    have h₂ := hedge j z₂ (mem_iInter.mp hz₂ j)
    change bit (y z₁ < height (A (u f)) (A (v f)) (B (u f)) (B (v f)) (x z₁)) *
      (bit (A (v f) ≤ x z₁) - bit (A (u f) ≤ x z₁)) = _ at h₁
    change bit (y z₂ < height (A (u f)) (A (v f)) (B (u f)) (B (v f)) (x z₂)) *
      (bit (A (v f) ≤ x z₂) - bit (A (u f) ≤ x z₂)) = _ at h₂
    dsimp [T]
    rw [h₁,h₂,hx₁,hx₂,sub_self]
  · simp

end
end PolygonDissection.RayParityGeometry

end

section
-- Source: PolygonDissection/Research/RowGraph/Angle.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.CornerDeletion.LowerBound

/-! # The two shore surpluses of a union of vertex components -/
namespace PolygonDissection.Research.CornerDeletion
open LeafComponentBalance LeafTreeSupport Finset
open scoped Classical BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable {u v : E → V} {P Q : Finset V} {w : E → ℝ} {turn : V → ℝ} {side : V → Bool}

omit [Fintype V] [DecidableEq V] in
theorem BipartiteAngles.mass_pos (a : BipartiteAngles u v w side P Q turn) (x) :
    0 < angleSum u v w x := by
  by_cases h : x ∈ P ∨ x ∈ Q
  · rw [a.corner x h]
    exact sub_pos.mpr (a.convex _ h).2
  push_neg at h
  rcases a.other _ h.1 h.2 with e|e <;> rw [e] <;> norm_num

omit [DecidableEq V] in
theorem BipartiteAngles.valence_pos (a : BipartiteAngles u v w side P Q turn) (x) :
    0 < degree u v x := by
  by_contra! small
  have z : angleSum u v w x = 0 := sum_eq_zero (fun i _ =>
    if_neg (fun inc => not_le_of_gt (degree_pos u v inc) small))
  exact (a.mass_pos x).ne z.symm

omit [Fintype V] in
theorem degree_total (s t : E → V) (C : Finset V) (hc : ∀ i, s i ∈ C ↔ t i ∈ C) :
    ∑ x ∈ C, degree s t x = 2 * (univ.filter (fun i => s i ∈ C)).card := by
  unfold degree
  rw [sum_comm]
  calc
    _ = ∑ i : E, ((if s i ∈ C then 1 else 0) + (if t i ∈ C then 1 else 0) : ℕ) := by
      apply sum_congr rfl
      intro i _
      rw [sum_add_distrib]
      apply congrArg₂ (· + ·)
      all_goals
        apply sum_supported
        · exact if_pos rfl
        · intro y ne; exact if_neg ne
    _ = _ := by simp [← hc,sum_boole,two_mul,sum_add_distrib]

/-- Count one incidence at a host corner or a straight mark, two
elsewhere. With genuine piece angles the remaining degree is nonnegative. -/
def shoreSurplus (u v : E → V) (P Q : Finset V) (w : E → ℝ)
    (side : V → Bool) (k : Bool) (x : V) : ℤ :=
  if side x = k then (degree u v x : ℤ) -
    (if x ∈ P ∨ x ∈ Q ∨ x ∈ marks u v P Q w then 1 else 2) else 0

theorem BipartiteAngles.surplus_nonneg (h : BipartiteAngles u v w side P Q turn)
    (g : ∀ e, w e ≠ 1 ∧ w e ≠ 2) (k : Bool) (x) :
    0 ≤ shoreSurplus u v P Q w side k x := by
  unfold shoreSurplus
  split
  · split
    · have := h.valence_pos x
      omega
    next p =>
      push_neg at p
      have := h.ordinary_degree g x p.1 p.2.1
      omega
  exact le_rfl

/-- Each straight mark or split host corner uses at least one unit.
The sets need not be closed under taking adjacent vertices. -/
theorem BipartiteAngles.sites_le_surplus (h : BipartiteAngles u v w side P Q turn)
    (g : ∀ e, w e ≠ 1 ∧ w e ≠ 2) (k : Bool) (C S : Finset V)
    (counted : ∀ y ∈ S, side y = k ∧ (y ∈ P ∨ y ∈ Q ∨ y ∈ marks u v P Q w) ∧
      2 ≤ degree u v y) :
    ((C ∩ S).card : ℤ) ≤ ∑ x ∈ C, shoreSurplus u v P Q w side k x := by
  rw [← filter_mem_eq_inter,← sum_boole]
  apply sum_le_sum
  intro x _
  split
  · next t =>
      obtain ⟨b,s,d⟩ := counted x t
      rw [shoreSurplus,if_pos b,if_pos s]
      omega
  exact h.surplus_nonneg g _ _

omit [Fintype V] in
theorem BipartiteAngles.shore_degree (h : BipartiteAngles u v w side P Q turn)
    (k : Bool) (S : Finset V) (closed : ∀ e, u e ∈ S ↔ v e ∈ S) :
    (∑ x ∈ S, if side x = k then degree u v x else 0) =
      (univ.filter (fun e => u e ∈ S)).card := by
  rw [← sum_filter]
  unfold degree
  rw [sum_comm,card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro e _
  rw [sum_add_distrib]
  calc
    _ = (if u e ∈ S.filter (fun x => side x = k) then 1 else 0) +
        (if v e ∈ S.filter (fun x => side x = k) then 1 else 0) := by
      apply congrArg₂ (· + ·)
      all_goals
        apply sum_supported
        · exact if_pos rfl
        · intro y ne; exact if_neg ne
    _ = _ := by cases k <;> simp [h.srcSide,h.dstSide,closed]

/-- An exact Euler identity on *either* shore. The two sums differ by
the imbalance of exterior angles (in half-turns). It applies to arbitrary
convex corners. The vertex set can contain several components. -/
theorem BipartiteAngles.shore_surplus (h : BipartiteAngles u v w side P Q turn)
    (k : Bool) (S : Finset V) (closed : ∀ e, u e ∈ S ↔ v e ∈ S) :
    2 * ((∑ x ∈ S, shoreSurplus u v P Q w side k x : ℤ) : ℝ) =
      ((S ∩ P).card : ℝ) + (S ∩ Q).card + (S ∩ marks u v P Q w).card -
        2 * chi u S + (if k then (1:ℝ) else -1) *
          ((∑ x ∈ S ∩ P, turn x) - ∑ x ∈ S ∩ Q, turn x) := by
  have point (x) :
      2 * (shoreSurplus u v P Q w side k x : ℝ) =
        2 * ((if side x = k then degree u v x else 0 : ℕ) : ℝ) - 2 +
          (if x ∈ P then 1 else 0) + (if x ∈ Q then 1 else 0) +
          (if x ∈ marks u v P Q w then 1 else 0) +
          (if k then (1:ℝ) else -1) * ((if x ∈ P then turn x else 0) -
            (if x ∈ Q then turn x else 0) + demand u v w x) := by
    rw [h.demand_eq]
    by_cases p : x ∈ P
    · have q : x ∉ Q := fun y => Bool.noConfusion ((h.left _ p).symm.trans (h.right _ y))
      cases k <;> simp [shoreSurplus,marks,h.left x p,p,q,h.corner x (.inl p)] <;> ring
    by_cases q : x ∈ Q
    · cases k <;> simp [shoreSurplus,marks,h.right x q,p,q,h.corner x (.inr q)] <;> ring
    rcases h.other x p q with e|e <;> cases k <;> cases b : side x <;>
      norm_num [shoreSurplus,marks,b,p,q,e] <;> ring
  have zero : ∑ x ∈ S, demand u v w x = 0 := by
    unfold demand
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [sum_sub_distrib]
    calc
      _ = (if u i ∈ S then w i else 0) - (if v i ∈ S then w i else 0) := by
        apply congrArg₂ (· - ·)
        all_goals
          apply sum_supported
          · exact if_pos rfl
          · intro y ne; exact if_neg ne
      _ = _ := by simp only [closed,sub_self]
  have eq := sum_congr (s₁ := S) rfl (fun x _ => point x)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← Nat.cast_sum,← Int.cast_sum,
    h.shore_degree k S closed,sum_boole,← sum_filter,filter_mem_eq_inter,zero,
    sum_const,nsmul_eq_mul] at eq
  rw [eq,chi,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  ring

/-- The difference between the two sums of host interior angles
(in half-turns) is congruent to the number of marks modulo two.
The subset can be any union of components. No regularity or common
angle unit is required. -/
theorem BipartiteAngles.interior_balance (h : BipartiteAngles u v w side P Q turn)
    (S : Finset V) (closed : ∀ e, u e ∈ S ↔ v e ∈ S) :
    ∃ t : ℤ, (∑ x ∈ S ∩ P, (1 - turn x)) - (∑ x ∈ S ∩ Q, (1 - turn x)) =
      ((S ∩ marks u v P Q w).card : ℝ) + 2*t := by
  refine ⟨(∑ x ∈ S, shoreSurplus u v P Q w side false x) + chi u S -
    (S ∩ Q).card - (S ∩ marks u v P Q w).card,?_⟩
  have eq := h.shore_surplus false S closed
  rw [if_neg Bool.false_ne_true] at eq
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,Int.cast_sub,Int.cast_add,
    Int.cast_natCast]
  linarith only [eq]

/-- Measure the interior angles on the two shores in units of π/d.
Only the corners present in the chosen components need to have the
specified angles. -/
theorem BipartiteAngles.angle_units (h : BipartiteAngles u v w side P Q turn)
    (S : Finset V) (closed : ∀ e, u e ∈ S ↔ v e ∈ S) (d l r : ℤ)
    (hp : ∀ x ∈ S ∩ P, (d : ℝ) * (1 - turn x) = l)
    (hq : ∀ x ∈ S ∩ Q, (d : ℝ) * (1 - turn x) = r) :
    ∃ t : ℤ, ((S ∩ P).card : ℤ) * l - (S ∩ Q).card * r =
      d * ((S ∩ marks u v P Q w).card + 2*t) := by
  obtain ⟨t,e⟩ := h.interior_balance S closed
  refine ⟨t,Int.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [← e,mul_sub,mul_sum,mul_sum,sum_eq_card_nsmul hp,sum_eq_card_nsmul hq]
  simp only [nsmul_eq_mul]

/-- The precise angle and mark congruence needed by RowGraph.Region.Valid.
The vertex set may comprise several original components. Absorption
may remove any even number of their marks. -/
theorem BipartiteAngles.region_angle (h : BipartiteAngles u v w side P Q turn)
    {m n : ℕ} (hp : ∀ x ∈ P, turn x = 2 / (m : ℝ)) (hq : ∀ x ∈ Q, turn x = 2 / (n : ℝ))
    (S : Finset V) (closed : ∀ e, u e ∈ S ↔ v e ∈ S)
    (e : ℕ) (absorbed : (S ∩ marks u v P Q w).card % 2 = e % 2) :
    ∃ z : ℤ, 2 * ((S ∩ P).card / (m : ℝ)) - 2 * ((S ∩ Q).card / (n : ℝ)) = z ∧
      (((S ∩ P).card : ℤ) - (S ∩ Q).card - z - e) % 2 = 0 := by
  obtain ⟨t,eq⟩ := h.interior_balance S closed
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at eq
  rw [sum_regular_turn (S ∩ P) (fun x hx => hp x (mem_inter.mp hx).2),
    sum_regular_turn (S ∩ Q) (fun x hx => hq x (mem_inter.mp hx).2),
    mul_div_assoc,mul_div_assoc] at eq
  refine ⟨(S ∩ P).card - (S ∩ Q).card - (S ∩ marks u v P Q w).card - 2*t,?_,by omega⟩
  push_cast
  linarith only [eq]

end
end PolygonDissection.Research.CornerDeletion
end

section
-- Source: PolygonDissection/Research/RowGraph/FanTree.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.TreeDifferences
-- import hoisted: import PolygonDissection.Research.RowGraph.Banks

/-! # A tree cannot sustain a change of colour around its vertices

If the port colours at a site are nonconstant, there must be at
least two distinct incident edges whose ports differ there. Such
edges would form a subgraph of minimum degree two, contradicting
existence of a leaf. There is no restriction on the number of owners,
the valence, or the type of the colours.
-/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport
open scoped Classical BigOperators
noncomputable section


open LeafVDComponent

/-- A function on a cyclic list cannot change at just one place.
Only the cycle of the two sites is relevant. -/
theorem cyclic_constant {X B : Type*} [Finite X] (σ : Perm X) (f : X → B)
    {x y : X} (s : σ.SameCycle x y)
    (unique : ∀ i j, σ.SameCycle x i → σ.SameCycle x j →
      f i ≠ f (σ i) → f j ≠ f (σ j) → i = j) : f x = f y := by
  by_contra h
  obtain ⟨i,xi,a,b⟩ := cycle_exit s (fun t => f x = f t) rfl h
  obtain ⟨j,yj,c,d⟩ := cycle_exit s.symm (fun t => f x ≠ f t) h (by simp)
  have ij := unique i j xi (s.trans yj) (fun e => b (a.trans e)) (fun e =>
    d (fun q => c (q.trans e.symm)))
  exact c (ij ▸ a)

section Tree
variable {V E X B : Type*} [Finite V] [Finite E]
variable (u v : E → V) (site : X → V) (edge : X → E) (mate : X → X)
variable (onto : Function.Surjective edge)
variable (span : ∀ d, (site d = u (edge d) ∧ site (mate d) = v (edge d)) ∨
  (site d = v (edge d) ∧ site (mate d) = u (edge d)))
variable (band : ∀ d, edge (mate d) = edge d)
variable (distinct : ∀ e, u e ≠ v e)
variable (paint : X → B)
variable (same : ∀ d, paint (mate d) = paint d)

def SplitAt (site : X → V) (edge : X → E) (paint : X → B) (d : X) :=
  ∃ e, site e = site d ∧ edge e = edge d ∧ paint e ≠ paint d

omit [Finite V] [Finite E] in
include span band distinct same in
theorem split_mate {d : X} (s : SplitAt site edge paint d) : SplitAt site edge paint (mate d) := by
  obtain ⟨e,hs,he,ne⟩ := s
  refine ⟨mate e,?_,by rw [band,band,he],by rw [same,same]; exact ne⟩
  have se := span e
  rw [he,hs] at se
  rcases se with ⟨a,b⟩|⟨a,b⟩ <;> rcases span d with ⟨c,g⟩|⟨c,g⟩
  · exact b.trans g.symm
  · exact (distinct _ (a.symm.trans c)).elim
  · exact (distinct _ (c.symm.trans a)).elim
  exact b.trans g.symm

/-- The local condition only needs to be checked when every corner
other than one candidate has agreeing arms. -/
def FanRule (site : X → V) (edge : X → E) (paint : X → B) : Prop :=
  ∀ d, (∀ e, site e = site d → SplitAt site edge paint e → edge e = edge d) →
    ∀ e, site e = site d → paint e = paint d

include span band distinct same in
theorem tree_site (rule : FanRule site edge paint) {r : V} (tree : rank u v r = 0)
    (x : X) (hx : Connected u v r (site x)) :
    ∀ y, site y = site x → paint y = paint x := by
  have here (a) {z} (p : site a = z) : LeafTreeSupport.incident u v z (edge a) :=
    (span a).elim (fun t => .inl (t.1.symm.trans p)) (fun t => .inr (t.1.symm.trans p))
  apply rule x
  intro a h ha
  exfalso
  let bad (i : E) := ∃ d, SplitAt site edge paint d ∧ edge d = i
  obtain ⟨z,_,_,⟨d,hd,rfl⟩,inc,only⟩ := subtree_leaf u v (site x)
    ((rank_invariant u v r hx).symm.trans tree) bad ⟨edge a,⟨a,ha,rfl⟩,here a h⟩
  have off (b) (hb : SplitAt site edge paint b) (eq : site b = z) : False := by
    have fixed := only _ ⟨b,hb,rfl⟩ (here b eq)
    obtain ⟨e,he,_,ne⟩ := hb
    refine ne (rule b (fun f hf sf => ?_) e he)
    exact (only _ ⟨f,sf,rfl⟩ (here f (hf.trans eq))).trans fixed.symm
  have hd' := split_mate u v site edge mate span band distinct paint same hd
  rcases span d with t|t <;> rcases inc with k|k
  · exact off d hd (t.1.trans k)
  · exact off _ hd' (t.2.trans k)
  · exact off _ hd' (t.2.trans k)
  exact off d hd (t.1.trans k)

include onto span band distinct same in
theorem tree_constant (rule : FanRule site edge paint) {r : V} (tree : rank u v r = 0)
    {x y : X} (hx : Connected u v r (site x)) (hy : Connected u v r (site y)) :
    paint x = paint y := by
  have path := (connected_iff_of_reach u v r hx _).mp hy
  suffices ∀ z, Connected u v (site x) z → ∀ t, site t = z → paint x = paint t from
    this _ path _ rfl
  intro z p
  induction p with
  | refl => exact fun t e => (tree_site u v site edge mate span band distinct paint same
      rule tree x hx t e).symm
  | @tail a b pa ab ih =>
    have hb : Connected u v r b := (hx.trans pa).tail ab
    obtain ⟨e,dir⟩ := ab
    obtain ⟨d,rfl⟩ := onto e
    have cross : ∃ i j, site i = a ∧ site j = b ∧ paint i = paint j := by
      rcases span d with ⟨p,q⟩|⟨p,q⟩ <;> rcases dir with ⟨l,k⟩|⟨l,k⟩
      · exact ⟨d,_,p.trans l,q.trans k,(same d).symm⟩
      · exact ⟨_,d,q.trans k,p.trans l,same d⟩
      · exact ⟨_,d,q.trans l,p.trans k,same d⟩
      exact ⟨d,_,p.trans k,q.trans l,(same d).symm⟩
    obtain ⟨i,j,hi,hj,ij⟩ := cross
    intro t ht
    exact (ih i hi).trans (ij.trans (tree_site u v site edge mate span band distinct paint same
      rule tree t (ht.symm ▸ hb) j (hj.trans ht.symm)))
end Tree

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/TotalEstimate.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.RimBlocks

/-! # Additivity and equality for the two shore estimates -/
namespace PolygonDissection.Research.RowGraph
open Equiv Equiv.Perm LeafPairTransport Finset
open scoped Classical BigOperators
noncomputable section

namespace Wiring
variable {I : Type*} [Fintype I] (W : Wiring I)

def taxes := ∑ b, (W.part b).toll
def reserve := ∑ b, (W.part b).circuits
def total := W.crossings + W.oddEnds false + W.oddEnds true + W.reserve + 2*W.taxes

theorem sum_odd_ends (k) : ∑ b, (W.part b).oddEnds k = W.oddEnds k :=
  (W.tally_parts _).symm

theorem sum_odd_cycles : ∑ b, (W.part b).oddCycles = W.oddCycles :=
  (W.tally_parts _).symm

theorem cycle_reserve : W.oddCycles ≤ W.reserve := by
  rw [← W.sum_odd_cycles]
  exact sum_le_sum fun b _ => Nat.le_add_right _ _

theorem even_reserve (none : W.EvenCycles) (loop : W.Loop) : 2 ≤ W.reserve := by
  obtain ⟨c,hc⟩ := loop
  obtain ⟨⟨b,y⟩,rfl⟩ := W.partition.surjective c
  change (W.record (W.pieceClass b y)).Closed at hc
  rw [W.record_piece] at hc
  have two : 2 ≤ (W.part b).circuits := by
    rw [circuits,if_pos ⟨W.even_part none b,y,hc⟩]
    omega
  exact two.trans (single_le_sum (f := fun j => (W.part j).circuits)
    (fun _ _ => Nat.zero_le _) (mem_univ _))

variable (h : ∀ b, (W.part b).Bounds)
include h

theorem sum_sides (k) : ∑ b, (W.part b).sides k = W.sides k := by
  rw [sides,W.tally_parts]
  have g := sum_congr (s₁ := univ) rfl (fun b _ => (h b).ends k)
  rw [g,← mul_sum];omega

theorem sum_crossings : ∑ b, (W.part b).crossings = W.crossings := by
  rw [crossings,W.tally_parts]
  have g := sum_congr (s₁ := univ) rfl (fun b _ => (h b).cross)
  rw [g,← mul_sum];omega

theorem total_eq : W.total = ∑ b, (W.part b).bill := by
  simp only [total,bill,sum_add_distrib,← mul_sum,W.sum_crossings h,W.sum_odd_ends,taxes,reserve]

theorem total_le : W.total ≤ W.tally WalkData.marks := by
  rw [W.total_eq h,W.tally_parts]
  exact sum_le_sum fun b _ => (h b).bound

theorem paid (eq : W.total = W.tally WalkData.marks) (b) :
    (W.part b).bill = (W.part b).tally WalkData.marks := by
  rw [W.total_eq h,W.tally_parts] at eq
  exact (sum_eq_sum_iff_of_le (fun j _ => (h j).bound)).mp eq _ (mem_univ b)

theorem sum_mix : ∑ b, ((W.part b).crossings + (W.part b).toll) = W.crossings + W.taxes :=
  by rw [sum_add_distrib,W.sum_crossings h];rfl

theorem total_mix (m : ¬W.Separated) : 1 ≤ W.crossings + W.taxes := by
  obtain ⟨b,hb⟩ := not_forall.mp m
  rw [← W.sum_mix h]
  exact ((W.part b).toll_pos (not_not.mp hb)).trans
    (single_le_sum (f := fun j => (W.part j).crossings + (W.part j).toll)
      (fun _ _ => Nat.zero_le _) (mem_univ _))

theorem twice_cross : W.tally WalkData.crosses = 2 * W.crossings := by
  rw [W.tally_parts,← W.sum_crossings h,mul_sum]
  exact sum_congr rfl fun b _ => (h b).cross

/-- If the two even rims communicate using at most two marks,
all the marks are in one block and there is no odd return or
closed circuit. -/
theorem small_total (m : ¬W.Separated) (ev : ∀ k, 2 ∣ W.sides k)
    (small : W.tally WalkData.marks ≤ 2) :
    W.tally WalkData.marks = 2 ∧ 0 < W.crossings ∧
    W.tally WalkData.odd = 0 ∧ W.reserve = 0 := by
  obtain ⟨b,hb⟩ := not_forall.mp m
  have mix := not_not.mp hb
  let q (j) := (W.part j).tally WalkData.marks
  have lower : 2 ≤ q b := (h b).mixing mix
  have total : ∑ j, q j = W.tally WalkData.marks := (W.tally_parts _).symm
  have rem := sum_erase_add _ q (mem_univ b)
  rw [total] at rem
  have zero (j) (ne : j ≠ b) : q j = 0 := (sum_eq_zero_iff.mp
    (show ∑ t ∈ univ.erase b, q t = 0 by omega) j (mem_erase.mpr ⟨ne,mem_univ _⟩))
  have even (k) : 2 ∣ (W.part b).sides k := by
    have l := sum_erase_add _ (fun j => (W.part j).sides k) (mem_univ b)
    rw [W.sum_sides h] at l
    try dsimp only at l
    have e : 2 ∣ ∑ j ∈ univ.erase b, (W.part j).sides k := by
      apply dvd_sum
      intro j hj
      have z : (W.part j).tally WalkData.marks = 0 := zero _ (mem_erase.mp hj).1
      have parity := (h j).parity
      have no : ¬(W.part j).Both := by
        intro a
        have := (h j).mixing a
        omega
      rw [Both,(h j).rim,(h j).rim] at no
      cases k <;> omega
    have := ev k
    omega
  obtain ⟨x,u,v,c⟩ := (h b).small mix (even false) (even true)
    (show q b ≤ 2 by omega)
  have odd : W.tally WalkData.odd = 0 := by
    rw [W.tally_parts]
    apply sum_eq_zero
    intro j _
    by_cases e : j = b
    · subst j
      rw [Wiring.odd_split,u,v]
      unfold circuits at c
      omega
    exact Nat.eq_zero_of_le_zero ((W.part j).odd_le.trans_eq (zero j e))
  refine ⟨by omega,?_,odd,?_⟩
  · rw [← W.sum_crossings h]
    exact x.trans_le (single_le_sum (f := fun j => (W.part j).crossings)
      (fun _ _ => Nat.zero_le _) (mem_univ b))
  apply sum_eq_zero
  intro j _
  by_cases e : j = b
  · rwa [e]
  have z : (W.part j).bill ≤ 0 := (h j).bound.trans_eq (zero _ e)
  unfold bill at z
  omega

end Wiring

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/DirectedCells.lean
-- import hoisted: import PolygonDissection.CornerOrientation

open Set
namespace PolygonDissection.DirectedCells
open CellOwnerWitness CellFaceOrder CellOrientation CornerOrientation
open GeometricSubdivision LocalPolygonGeometry CommonEdgeOwners AffineSectorTransport

noncomputable section

def directedStart {n : ℕ} (v : Fin n → Plane) {s : Fin n → Finset ℝ}
    (forward : Bool) (d : FaceCell s) : Plane :=
  if forward then startPoint v d else endPoint v d

def directedEnd {n : ℕ} (v : Fin n → Plane) {s : Fin n → Finset ℝ}
    (forward : Bool) (d : FaceCell s) : Plane :=
  if forward then endPoint v d else startPoint v d

theorem inverse_iterate_cancel {A : Type*} (e : Equiv.Perm A) (a : A) (m : ℕ) :
    ((e.symm : A → A)^[m]) (((e : A → A)^[m]) a) = a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply (e.symm : A → A),
      Function.iterate_succ_apply' (e : A → A),e.symm_apply_apply]
    exact ih

theorem inverse_reaches {A : Type*} (e : Equiv.Perm A)
    (h : ∀ a b : A, ∃ m : ℕ, ((e : A → A)^[m]) a = b) :
    ∀ a b : A, ∃ m : ℕ, ((e.symm : A → A)^[m]) a = b := by
  intro a b
  obtain ⟨m,hm⟩ := h b a
  exact ⟨m,hm ▸ inverse_iterate_cancel e b m⟩

/-- Changing the orientation of an entire face only exchanges the
endpoints and takes the inverse permutation. All cycle and vertex
injectivity properties survive; no new boundary ordering is built. -/
theorem orient_face {n : ℕ} (v : Fin n → Plane) (s : Fin n → Finset ℝ)
    (forward : Bool)
    (f : Equiv.Perm (FaceCell s))
    (hf : ∀ d, startPoint v (f d) = endPoint v d)
    (hinj : Function.Injective (startPoint v : FaceCell s → Plane))
    (hreach : ∀ a b : FaceCell s, ∃ m : ℕ, ((f : FaceCell s → FaceCell s)^[m]) a = b) :
    ∃ g : Equiv.Perm (FaceCell s),
      (∀ d, directedStart v forward (g d) = directedEnd v forward d) ∧
      Function.Injective (directedStart v forward : FaceCell s → Plane) ∧
      (∀ a b : FaceCell s, ∃ m : ℕ, ((g : FaceCell s → FaceCell s)^[m]) a = b) := by
  cases forward
  · refine ⟨f.symm,?_,?_,inverse_reaches f hreach⟩
    · intro d
      change endPoint v (f.symm d) = startPoint v d
      have h := hf (f.symm d)
      rw [f.apply_symm_apply] at h
      exact h.symm
    · intro a b h
      change endPoint v a = endPoint v b at h
      exact f.injective (hinj ((hf a).trans (h.trans (hf b).symm)))
  · exact ⟨f,hf,hinj,hreach⟩

theorem midpoint_raw (a b : Plane) (u w : ℝ) :
    edgePoint (edgePoint a b u) (edgePoint a b w) (1/2) =
      edgePoint a b ((u+w)/2) := by
  apply Prod.ext <;> dsimp [edgePoint] <;> ring

theorem cell_left_germ (P : Set Plane) {n : ℕ} (v : Fin n → Plane)
    (s : Fin n → Finset ℝ) (forward : Bool)
    (hbound : ∀ k t, t ∈ s k → 0 ≤ t ∧ t ≤ 1)
    (hbit : ∀ k t, 0 < t → t < 1 →
      SideAt P (v k) (v (ProblemStatement.next k))
        (edgePoint (v k) (v (ProblemStatement.next k)) t) forward)
    (d : FaceCell s) :
    SideAt P (directedStart v forward d) (directedEnd v forward d)
      (edgePoint (directedStart v forward d) (directedEnd v forward d) (1/2)) true := by
  let a := v d.1
  let b := v (ProblemStatement.next d.1)
  let u := lower d.2
  let w := upper d.2
  have huw : u < w := d.2.property.1
  have hu0 : 0 ≤ u := (hbound d.1 _ d.2.val.1.property).1
  have hw1 : w ≤ 1 := (hbound d.1 _ d.2.val.2.property).2
  have h := hbit d.1 ((u+w)/2) (by linarith) (by linarith)
  have hh := sideAt_subsegment P a b (edgePoint a b ((u+w)/2)) u w huw forward h
  cases forward
  · change SideAt P (edgePoint a b w) (edgePoint a b u)
      (edgePoint (edgePoint a b w) (edgePoint a b u) (1/2)) true
    rw [midpoint_raw,add_comm w u]
    exact sideAt_reverse P _ _ _ false hh
  · change SideAt P (edgePoint a b u) (edgePoint a b w)
      (edgePoint (edgePoint a b u) (edgePoint a b w) (1/2)) true
    rw [midpoint_raw]
    exact hh

theorem directed_endpoints_ne {n : ℕ} (v : Fin n → Plane)
    (hn : 3 ≤ n) (hv : Function.Injective v) {s : Fin n → Finset ℝ}
    (forward : Bool) (d : FaceCell s) :
    directedStart v forward d ≠ directedEnd v forward d := by
  have hab : v d.1 ≠ v (ProblemStatement.next d.1) := by
    intro h
    exact SimplePolygonLocal.next_ne_self hn d.1 ((hv h).symm)
  have h : startPoint v d ≠ endPoint v d := by
    intro he
    exact (ne_of_lt d.2.property.1) (edgePoint_injective _ _ hab he)
  cases forward
  · exact h.symm
  · exact h

theorem directed_endpoint_set {n : ℕ} (v : Fin n → Plane)
    {s : Fin n → Finset ℝ} (forward : Bool) (d : FaceCell s) :
    ({directedStart v forward d,directedEnd v forward d} : Set Plane) =
      {startPoint v d,endPoint v d} := by
  cases forward
  · change ({endPoint v d,startPoint v d} : Set Plane) = {startPoint v d,endPoint v d}
    ext x
    simp only [mem_insert_iff,mem_singleton_iff,or_comm]
  · rfl

/-- Retain the existing dependent occurrence type. A face permutation
is stored per label, and the global permutation is their sigma sum.
This data is an output of the geometric theorem, not a new assumption
on the original problem. -/
structure Data {I : Type*} (n : I → ℕ) (v : ∀ i, Fin (n i) → Plane)
    (s : ∀ i, Fin (n i) → Finset ℝ) (Q : I → Set Plane) where
  forward : I → Bool
  face : ∀ i, Equiv.Perm (FaceCell (s i))
  twin : Occurrence n s → Occurrence n s
  twin_involutive : Function.Involutive twin
  twin_other : ∀ d, (twin d).1 ≠ d.1
  twin_cell : ∀ d, occurrenceSet v s (twin d) = occurrenceSet v s d
  endpoint : ∀ i (d : FaceCell (s i)), directedStart (v i) (forward i) (face i d) =
    directedEnd (v i) (forward i) d
  start_injective : ∀ i, Function.Injective
    (directedStart (v i) (forward i) : FaceCell (s i) → Plane)
  reaches : ∀ i (a b : FaceCell (s i)),
    ∃ m : ℕ, (((face i : FaceCell (s i) → FaceCell (s i))^[m]) a) = b
  left_germ : ∀ i (d : FaceCell (s i)), SideAt (Q i)
    (directedStart (v i) (forward i) d) (directedEnd (v i) (forward i) d)
    (edgePoint (directedStart (v i) (forward i) d)
      (directedEnd (v i) (forward i) d) (1/2)) true
  nondegenerate : ∀ i (d : FaceCell (s i)), directedStart (v i) (forward i) d ≠
    directedEnd (v i) (forward i) d
  twin_reverse : ∀ d,
    directedStart (v (twin d).1) (forward (twin d).1) (twin d).2 =
      directedEnd (v d.1) (forward d.1) d.2 ∧
    directedEnd (v (twin d).1) (forward (twin d).1) (twin d).2 =
      directedStart (v d.1) (forward d.1) d.2

def Data.phi {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) : Equiv.Perm (Occurrence n s) :=
  Equiv.sigmaCongrRight D.face

def Data.start {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) (d : Occurrence n s) : Plane :=
  directedStart (v d.1) (D.forward d.1) d.2

def Data.finish {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) (d : Occurrence n s) : Plane :=
  directedEnd (v d.1) (D.forward d.1) d.2

theorem Data.phi_endpoint {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) (d : Occurrence n s) :
    D.start (D.phi d) = D.finish d := D.endpoint d.1 d.2

theorem Data.twin_ne {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) (d : Occurrence n s) :
    D.twin d ≠ d := fun h => D.twin_other d (congrArg Sigma.fst h)

/-- Rotation is a permutation preserving the start vertex. Fixed-point
freeness and one orbit per vertex are separate geometric facts. -/
def Data.rho {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) : Equiv.Perm (Occurrence n s) :=
  (show Equiv.Perm (Occurrence n s) from
    ⟨D.twin,D.twin,D.twin_involutive,D.twin_involutive⟩).trans D.phi

theorem Data.rho_start {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) (d : Occurrence n s) :
    D.start (D.rho d) = D.start d := by
  change D.start (D.phi (D.twin d)) = D.start d
  rw [D.phi_endpoint]
  exact (D.twin_reverse d).2


theorem Data.rho_ne {I : Type*} {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) (d : Occurrence n s) :
    D.rho d ≠ d := by
  intro h
  have he := congrArg Sigma.fst h
  change (D.twin d).1 = d.1 at he
  exact D.twin_other d he

/-- On a vertex fiber the owner projection is injective. In particular
the degree is bounded by the number of faces without sorting rays. -/
theorem Data.vertex_degree_le {I : Type*} [Fintype I]
    {n : I → ℕ} {v : ∀ i, Fin (n i) → Plane}
    {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
    (D : Data n v s Q) (p : Plane) :
    Nat.card {d : Occurrence n s // D.start d = p} ≤ Fintype.card I := by
  classical
  letI : Fintype (Occurrence n s) := Fintype.ofFinite _
  letI : Fintype {d : Occurrence n s // D.start d = p} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_le_of_injective (fun d : {d : Occurrence n s // D.start d = p} => d.val.1)
  rintro ⟨⟨i,a⟩,ha⟩ ⟨⟨j,b⟩,hb⟩ h
  change i = j at h
  subst j
  have he : a = b := D.start_injective i (ha.trans hb.symm)
  subst b
  rfl

/-- The actual boundary witness and exact subdivision produce the
directed face data. No orientation or rotation hypothesis is added. -/
theorem assemble {I : Type*} [Fintype I]
    (Q : I → Set Plane) (n : I → ℕ) (v : ∀ i, Fin (n i) → Plane)
    (s : ∀ i, Fin (n i) → Finset ℝ) (V : Finset Plane)
    (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
    (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
    (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
      (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
      (x = v i l ∨ x = v i (ProblemStatement.next l)))
    (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
      edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
    (hvmem : ∀ i k, v i k ∈ V)
    (hc : ∀ i, IsClosed (Q i))
    (hreg : ∀ i, closure (interior (Q i)) = Q i)
    (hdis : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))))
    (twin : Occurrence n s → Occurrence n s) (ht : Function.Involutive twin)
    (htcell : ∀ d, occurrenceSet v s (twin d) = occurrenceSet v s d)
    (htother : ∀ d, (twin d).1 ≠ d.1) :
    Nonempty (Data n v s Q) := by
  classical
  have h0 (i : I) (k : Fin (n i)) : 0 ∈ s i k :=
    (hex i k 0).mpr ⟨le_refl _,zero_le_one,by simpa [edgePoint] using hvmem i k⟩
  have h1 (i : I) (k : Fin (n i)) : 1 ∈ s i k :=
    (hex i k 1).mpr ⟨zero_le_one,le_refl _,by
      simpa [edgePoint] using hvmem i (ProblemStatement.next k)⟩
  have hbound (i : I) (k : Fin (n i)) (t : ℝ) (hm : t ∈ s i k) :
      0 ≤ t ∧ t ≤ 1 := ⟨((hex i k t).mp hm).1,((hex i k t).mp hm).2.1⟩
  have hbits (i : I) := raw_face_side (Q i) (v i) (hn i) (hv i) (hb i) (hs i) (hc i) (hreg i)
  choose bit hbit using hbits
  have hfaces (i : I) :
      ∃ g : Equiv.Perm (FaceCell (s i)),
        (∀ d, directedStart (v i) (bit i) (g d) = directedEnd (v i) (bit i) d) ∧
        Function.Injective (directedStart (v i) (bit i) : FaceCell (s i) → Plane) ∧
        (∀ a b : FaceCell (s i), ∃ m : ℕ, ((g : FaceCell (s i) → FaceCell (s i))^[m]) a = b) := by
    obtain ⟨f,hf⟩ := face_successor (s i) (h0 i) (h1 i) (hbound i)
    exact orient_face (v i) (s i) (bit i) f
      (face_successor_endpoint (v i) f hf)
      (startPoint_injective (v i) (hn i) (hv i) (hs i) (s i) (hbound i))
      (face_iterate_reaches (s i) (hbound i) f hf)
  choose g hg hginj hgreach using hfaces
  have hleft (i : I) (d : FaceCell (s i)) :=
    cell_left_germ (Q i) (v i) (s i) (bit i) (hbound i) (hbit i) d
  have hne (i : I) (d : FaceCell (s i)) :=
    directed_endpoints_ne (v i) (hn i) (hv i) (bit i) d
  refine ⟨⟨bit,g,twin,ht,htother,htcell,hg,hginj,hgreach,hleft,hne,?_⟩⟩
  intro d
  let e := twin d
  have hset : ({directedStart (v e.1) (bit e.1) e.2,
      directedEnd (v e.1) (bit e.1) e.2} : Set Plane) =
      {directedStart (v d.1) (bit d.1) d.2,
      directedEnd (v d.1) (bit d.1) d.2} := by
    rw [directed_endpoint_set,directed_endpoint_set]
    exact occurrence_endpoint_pair v s V hex e d (htcell d)
  exact left_germs_force_swap (Q e.1) (Q d.1) _ _ _ _
    (hne e.1 e.2) hset (hdis (htother d)) (hleft e.1 e.2) (hleft d.1 d.2)

/-- Original dissection to directed cell data, retaining the exact same
raw witness and subdivision, for all real pieces and the exterior. -/
theorem dissection_directed_cells {I : Type*} [Fintype I]
    (X : Set Plane) (P : I → Set Plane)
    (hX : ProblemStatement.SimplePolygon X)
    (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ n : Option I → ℕ, ∃ v : ∀ i, Fin (n i) → Plane,
    ∃ s : ∀ i, Fin (n i) → Finset ℝ,
      (∀ i, 3 ≤ n i) ∧
      (∀ i, Function.Injective (v i)) ∧
      (∀ i, frontier (withExterior X P i) = ⋃ k, ProblemStatement.edge (v i) k) ∧
      (∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
        (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
        (x = v i l ∨ x = v i (ProblemStatement.next l))) ∧
      (∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
        edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈
          (Finset.univ.biUnion (fun j => Finset.univ.image (v j)))) ∧
      Nonempty (Data n v s (withExterior X P)) := by
  classical
  obtain ⟨n,v,s,hn,hv,hb,hs,hex,twin,ht,htpair⟩ :=
    dissection_cell_pairing X P hX hP hcover hdis
  obtain ⟨hc,hreg,_,hpair⟩ := withExterior_data X P hX hP hcover hdis
  refine ⟨n,v,s,hn,hv,hb,hs,hex,?_⟩
  let V : Finset Plane := Finset.univ.biUnion (fun i => Finset.univ.image (v i))
  have hvmem (i : Option I) (k : Fin (n i)) : v i k ∈ V := by
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ i,Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩
  exact assemble (withExterior X P) n v s V hn hv hb hs hex hvmem hc hreg hpair
    twin ht (fun d => (htpair d).2.1) (fun d => (htpair d).2.2)

end
end PolygonDissection.DirectedCells
end
#print axioms PolygonDissection.CornerOrientation.raw_face_side
