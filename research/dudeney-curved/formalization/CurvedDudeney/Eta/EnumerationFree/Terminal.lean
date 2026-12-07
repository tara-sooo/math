import CurvedDudeney.Eta.EnumerationFree.Square
import CurvedDudeney.EnumerationFree.FiniteGraph

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Eta

open Set
open scoped BigOperators

/-- Concentration of the three triangle tips. The component index is
arbitrary; at most one component need not obey the angle congruence. -/
theorem three_tips_one_component {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℕ) (exception : ι)
    (htotal : ∑ i, t i = 3)
    (hbal : ∀ i, i ≠ exception → t i % 3 = 0) :
    ∃ i, t i = 3 := by
  have hle (i : ι) : t i ≤ 3 := by
    rw [← htotal]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (t j)) (Finset.mem_univ i)
  by_cases H : ∃ i, t i = 3
  · exact H
  · have hz (i : ι) (hi : i ≠ exception) : t i = 0 := by
      have hne : t i ≠ 3 := fun he => H ⟨i,he⟩
      have hm := hbal i hi
      have hb := hle i
      omega
    have he : ∑ i, t i = t exception := by
      exact Finset.sum_eq_single exception (fun i _ hi => hz i hi)
        (fun hn => (hn (Finset.mem_univ exception)).elim)
    exact False.elim (H ⟨exception,he.symm.trans htotal⟩)

/-- The angle and degree identities force a three-leaf tree with one
trivalent vertex. This lemma does not assume a bound on the number of
other components, and uses no enumeration of graph shapes.
The physical realization of the identities is a separate obligation. -/
theorem three_tip_tree_of_component_counts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t s leaves branches rank : ι → ℕ) (exception : ι)
    (htotal : ∑ i, t i = 3)
    (hangle : ∀ i, i ≠ exception → ∃ u v : ℤ,
      4*(t i : ℤ)+6*u = 3*(s i : ℤ)+6*v)
    (htip : ∀ i, t i ≤ leaves i)
    (hbranch : ∑ i, branches i ≤ 1)
    (heuler : ∀ i, (leaves i : ℤ) = 2-2*(rank i : ℤ)+(branches i : ℤ)) :
    ∃ i, t i = 3 ∧ leaves i = 3 ∧ branches i = 1 ∧ rank i = 0 := by
  have hbal (i : ι) (hi : i ≠ exception) : t i % 3 = 0 := by
    obtain ⟨u,v,he⟩ := hangle i hi
    omega
  obtain ⟨i,hi⟩ := three_tips_one_component t exception htotal hbal
  have hb : branches i ≤ 1 := le_trans
    (Finset.single_le_sum (fun j _ => Nat.zero_le (branches j)) (Finset.mem_univ i))
    hbranch
  have hl := htip i
  have he := heuler i
  exact ⟨i,hi,by omega,by omega,by omega⟩

/-- Once the component containing the three tips is known, all other
components have no trivalent vertices. -/
theorem other_component_branchless {ι : Type*} [Fintype ι] [DecidableEq ι]
    (branches : ι → ℕ) (i j : ι) (hij : i ≠ j)
    (hi : branches i = 1) (hbudget : ∑ k, branches k ≤ 1) :
    branches j = 0 := by
  have hsub : ({i,j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => Nat.zero_le (branches k))
  simp [Finset.sum_insert, hij] at hle
  omega

#print axioms three_tips_one_component
#print axioms three_tip_tree_of_component_counts
#print axioms other_component_branchless


/-! Actual selected-corner graph. Its edges are intrinsic points, not
pairs of parametrized arcs; repeated parametrizations introduce no extra
edges. Different owners at the same two physical sites remain distinct. -/

def selectedEnd {D : Three} (a : IntrinsicArc D) (b : Bool) : IntrinsicPoint D :=
  if b then ⟨a.owner,a.arc.finish,a.boundary (Alpha.arc_finish_mem a.arc)⟩
  else ⟨a.owner,a.arc.start,a.boundary (Alpha.arc_start_mem a.arc)⟩

def selectedEnds {D : Three} {I : Incidence D} (F : Skeleton I) :
    Finset (IntrinsicPoint D) := by
  classical
  exact (F.selected.toFinset ×ˢ (Finset.univ : Finset Bool)).image
    (fun ab => selectedEnd ab.1 ab.2)

theorem straightCorner_mem_selectedEnds {D : Three} {I : Incidence D}
    {F : Skeleton I} {p : IntrinsicPoint D} (hp : StraightCorner F p) :
    p ∈ selectedEnds F := by
  classical
  obtain ⟨a,ha,b,hb,hoa,hob,hne,he,hf⟩ := hp
  unfold selectedEnds
  rcases he with he | he
  · apply Finset.mem_image.mpr
    refine ⟨(a,false),Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ha,Finset.mem_univ _⟩,?_⟩
    exact Beta.intrinsic_eq hoa he.symm
  · apply Finset.mem_image.mpr
    refine ⟨(a,true),Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ha,Finset.mem_univ _⟩,?_⟩
    exact Beta.intrinsic_eq hoa he.symm

def straightCorners {D : Three} {I : Incidence D} (F : Skeleton I) :
    Finset (IntrinsicPoint D) := by
  classical
  exact (selectedEnds F).filter (StraightCorner F)

theorem mem_straightCorners {D : Three} {I : Incidence D} {F : Skeleton I}
    (p : IntrinsicPoint D) : p ∈ straightCorners F ↔ StraightCorner F p := by
  classical
  unfold straightCorners
  rw [Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨straightCorner_mem_selectedEnds h,h⟩⟩

def straightSites {D : Three} {I : Incidence D} (F : Skeleton I) (c : Placement) :
    Finset Plane := by
  classical
  exact (straightCorners F).image (physical c)

def actualStraightGraph {D : Three} {I : Incidence D} (F : Skeleton I) :
    EnumerationFree.BipartiteCorners
      {p : IntrinsicPoint D // p ∈ straightCorners F}
      {x : Plane // x ∈ straightSites F .source}
      {x : Plane // x ∈ straightSites F .target} := by
  classical
  refine ⟨fun p => ⟨physical .source p.val,?_⟩,
    fun p => ⟨physical .target p.val,?_⟩⟩
  · unfold straightSites
    exact Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩
  · unfold straightSites
    exact Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩

def straightAt {D : Three} {I : Incidence D} (F : Skeleton I)
    (c : Placement) (x : Plane) : Finset (IntrinsicPoint D) := by
  classical
  exact (straightCorners F).filter (fun p => physical c p = x)

/-- The actual graph degree is bounded by the number of actual owners;
parallel edges are not collapsed by the physical-site maps. -/
theorem straightAt_card_le_owners {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (F : Skeleton I) (c : Placement) (x : Plane) :
    (straightAt F c x).card ≤ (actualOwners D c x).card := by
  classical
  have hinj : Set.InjOn (fun p : IntrinsicPoint D => p.owner)
      (↑(straightAt F c x) : Set (IntrinsicPoint D)) := by
    intro p hp q hq he
    change p ∈ straightAt F c x at hp
    change q ∈ straightAt F c x at hq
    rw [straightAt,Finset.mem_filter] at hp hq
    have hp' := hp.2
    have hq' := hq.2
    exact Beta.physical_owner_injective c he (hp'.trans hq'.symm)
  have hsub : (straightAt F c x).image IntrinsicPoint.owner ⊆ actualOwners D c x := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    rw [straightAt,Finset.mem_filter] at hp
    rw [← hp.2]
    exact J.actualBoundary c p
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

theorem straightAt_card_le_three {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (F : Skeleton I) (c : Placement) (x : Plane) :
    (straightAt F c x).card ≤ 3 :=
  (straightAt_card_le_owners J F c x).trans (Alpha.owners_card_le_three D c x)

/-- A connected open boundary interval between endpoints which cannot
share an owner necessarily contains an actual exterior junction. -/
theorem open_boundary_path_has_junction (D : Three) (c : Placement)
    (f : ℝ → Plane) (hf : Continuous f)
    (hfront : ∀ t, 0<t → t<1 → f t ∈ frontier (outerRegion c))
    (hends : ∀ i, f 0 ∈ D.placed c i → f 1 ∈ D.placed c i → False) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ ExteriorJunction D c (f t) := by
  let U := f '' Set.Ioo (0:ℝ) 1
  have hc : IsConnected U := (isConnected_Ioo (by norm_num : (0:ℝ)<1)).image f hf.continuousOn
  have hs : U ⊆ frontier (outerRegion c) := by
    rintro _ ⟨t,ht,rfl⟩
    exact hfront t ht.1 ht.2
  by_contra H
  have hn : ∀ p∈U, ¬ ExteriorJunction D c p := by
    rintro _ ⟨t,ht,rfl⟩ hj
    exact H ⟨t,ht.1,ht.2,hj⟩
  obtain ⟨i,hi⟩ := Alpha.outer_arc_one_owner hc hs hn
  have hpre : Set.Ioo (0:ℝ) 1 ⊆ f ⁻¹' D.placed c i := by
    intro t ht
    exact hi ⟨t,ht,rfl⟩
  have hcl := closure_minimal hpre ((Alpha.placedClosed D c i).preimage hf)
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hcl
  exact hends i (hcl ⟨le_rfl,by norm_num⟩) (hcl ⟨by norm_num,le_rfl⟩)

def triangleSidePoint (k : Fin 3) (t : ℝ) : Plane :=
  if k.val=0 then point (2*t) 0
  else if k.val=1 then point t (h*t)
  else point (2-t) (h*t)

theorem triangleSidePoint_continuous (k : Fin 3) : Continuous (triangleSidePoint k) := by
  fin_cases k <;> unfold triangleSidePoint <;> norm_num <;>
    exact point_continuous (by fun_prop) (by fun_prop)

theorem triangle_edge_frontier {p : Plane} (hp : p ∈ triangle)
    (he : p 1=0 ∨ p 1=h*p 0 ∨ p 1=h*(2-p 0)) : p ∈ frontier triangle := by
  refine ⟨subset_closure hp,?_⟩
  intro hI
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hI
  have hnear (q : Plane) (hd : dist q p ^ 2=(ε/2)^2) : q ∈ triangle := by
    have heq : dist q p=ε/2 := nonneg_eq_of_sq_eq dist_nonneg (by positivity) hd
    exact interior_subset (hball (Metric.mem_ball.mpr (by linarith)))
  rcases he with h0 | h1 | h2
  · have hq := hnear (point (p 0) (p 1-ε/2)) (by
      rw [plane_dist_sq,point_zero,point_one]; ring)
    change 0 ≤ point (p 0) (p 1-ε/2) 1 ∧ _ at hq
    have hc := hq.1
    simp only [point_one] at hc
    linarith
  · have hq := hnear (point (p 0) (p 1+ε/2)) (by
      rw [plane_dist_sq,point_zero,point_one]; ring)
    change _ ∧ point (p 0) (p 1+ε/2) 1 ≤ h*point (p 0) (p 1+ε/2) 0 ∧ _ at hq
    have hc := hq.2.1
    simp only [point_one,point_zero] at hc
    linarith
  · have hq := hnear (point (p 0) (p 1+ε/2)) (by
      rw [plane_dist_sq,point_zero,point_one]; ring)
    change _ ∧ _ ∧ point (p 0) (p 1+ε/2) 1 ≤ h*(2-point (p 0) (p 1+ε/2) 0) at hq
    have hc := hq.2.2
    simp only [point_one,point_zero] at hc
    linarith

theorem triangleSidePoint_frontier (k : Fin 3) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    triangleSidePoint k t ∈ frontier triangle := by
  have hh := h_pos
  have h0 := mul_nonneg hh.le ht0
  have h1 := mul_nonneg hh.le (sub_nonneg.mpr ht1)
  apply triangle_edge_frontier
  · fin_cases k <;> norm_num [triangleSidePoint,triangle,h] at *
    all_goals repeat' apply And.intro
    all_goals nlinarith
  · fin_cases k
    · left
      simp [triangleSidePoint]
    · right
      left
      simp [triangleSidePoint]
    · right
      right
      simp [triangleSidePoint]

theorem triangleSidePoint_endpoints (k : Fin 3) :
    ∃ i j : Fin 3, i ≠ j ∧ triangleSidePoint k 0 = Alpha.triangleCorner i ∧
      triangleSidePoint k 1 = Alpha.triangleCorner j := by
  fin_cases k
  · refine ⟨0,1,by decide,?_,?_⟩
    all_goals ext l <;> fin_cases l <;> norm_num [triangleSidePoint,Alpha.triangleCorner,h]
    all_goals rfl
  · refine ⟨0,2,by decide,?_,?_⟩
    all_goals ext l <;> fin_cases l <;> norm_num [triangleSidePoint,Alpha.triangleCorner,h]
    all_goals rfl
  · refine ⟨1,2,by decide,?_,?_⟩
    all_goals ext l <;> fin_cases l <;> norm_num [triangleSidePoint,Alpha.triangleCorner,h]
    all_goals rfl

theorem triangleSide_has_junction (D : Three) (k : Fin 3) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ ExteriorJunction D .source (triangleSidePoint k t) := by
  obtain ⟨i,j,hij,h0,h1⟩ := triangleSidePoint_endpoints k
  apply open_boundary_path_has_junction D .source _ (triangleSidePoint_continuous k)
  · intro t ht0 ht1
    exact triangleSidePoint_frontier k t ht0.le ht1.le
  · intro owner ha hb
    rw [h0] at ha
    rw [h1] at hb
    exact Alpha.distinct_corners_distinct_owners D hij ha hb

theorem triangleSide_open_disjoint {i j : Fin 3} (hij : i ≠ j)
    {t u : ℝ} (ht0 : 0<t) (ht1 : t<1) (hu0 : 0<u) (hu1 : u<1) :
    triangleSidePoint i t ≠ triangleSidePoint j u := by
  intro he
  have he0 := congrArg (fun p : Plane => p 0) he
  have he1 := congrArg (fun p : Plane => p 1) he
  have hh := h_pos
  have ht := mul_pos hh ht0
  have hu := mul_pos hh hu0
  fin_cases i <;> fin_cases j
  all_goals try contradiction
  all_goals norm_num [triangleSidePoint] at he0 he1
  all_goals try rcases he1 with he1 | he1
  all_goals nlinarith

theorem source_junctions_ge_three {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) : 3 ≤ (J.junctions .source).card := by
  classical
  choose t ht0 ht1 hj using triangleSide_has_junction D
  let f : Fin 3 → Plane := fun k => triangleSidePoint k (t k)
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    exact triangleSide_open_disjoint hn (ht0 i) (ht1 i) (ht0 j) (ht1 j) he
  have hsub : (Finset.univ.image f) ⊆ J.junctions .source := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    exact (J.junctionExact .source _).mpr (hj k)
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at hc

theorem target_junctions_ge_two {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) : 2 ≤ (J.junctions .target).card := by
  classical
  obtain ⟨x,hx,hx0⟩ := halfPath_has_junction D 0
  obtain ⟨y,hy,hy2⟩ := halfPath_has_junction D 2
  have hne : x ≠ y := by
    intro he
    subst y
    exact half02_disjoint (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))) x ⟨hx0,hy2⟩
  have hsub : ({x,y} : Finset Plane) ⊆ J.junctions .target := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (J.junctionExact .target _).mpr hx
    · exact (J.junctionExact .target _).mpr hy
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_pair hne] at hc

def tripleSitesAt {D : Three} {I : Incidence D} (J : IncidenceGeometry I)
    (c : Placement) : Finset Plane := by
  classical
  exact J.triples c ∪ (J.junctions c).filter (fun x => (actualOwners D c x).card = 3)

theorem mem_tripleSitesAt {D : Three} {I : Incidence D} (J : IncidenceGeometry I)
    (c : Placement) (x : Plane) : x ∈ tripleSitesAt J c ↔ TripleSite D c x := by
  classical
  unfold tripleSitesAt TripleSite
  rw [Finset.mem_union,Finset.mem_filter,J.tripleExact,J.junctionExact]

theorem junction_triple_budget {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (c : Placement) :
    (J.junctions c).card + (tripleSitesAt J c).card ≤ 4 := by
  classical
  let A := J.junctions c
  let B := A.filter (fun x => (actualOwners D c x).card = 3)
  have hterm (x : Plane) (hx : x ∈ A) :
      (actualOwners D c x).card - 1 = 1 + if (actualOwners D c x).card = 3 then 1 else 0 := by
    have hl := ((J.junctionExact c x).mp hx).2
    have hu := Alpha.owners_card_le_three D c x
    split <;> omega
  have hp : I.portCount c = A.card + B.card := by
    rw [J.portExact]
    change (∑ x ∈ A, ((actualOwners D c x).card - 1)) = A.card + B.card
    rw [Finset.sum_congr rfl hterm,Finset.sum_add_distrib,← Finset.card_filter]
    simp [B]
  have hu : (tripleSitesAt J c).card ≤ (J.triples c).card + B.card :=
    Finset.card_union_le _ _
  have hb := I.budget c
  rw [hp,J.tripleCountExact] at hb
  change A.card + (tripleSitesAt J c).card ≤ 4
  omega

def tripleSites {D : Three} {I : Incidence D} (J : IncidenceGeometry I) :
    Finset (Placement × Plane) := by
  classical
  exact ((tripleSitesAt J .source).image (fun x => (Placement.source,x))) ∪
    ((tripleSitesAt J .target).image (fun x => (Placement.target,x)))

theorem mem_tripleSites {D : Three} {I : Incidence D} (J : IncidenceGeometry I)
    (c : Placement) (x : Plane) : (c,x) ∈ tripleSites J ↔ TripleSite D c x := by
  classical
  cases c <;> simp [tripleSites,mem_tripleSitesAt]

theorem total_triple_budget {D : Three} {I : Incidence D} (J : IncidenceGeometry I) :
    (tripleSites J).card ≤ 3 := by
  classical
  have hT := source_junctions_ge_three J
  have hS := target_junctions_ge_two J
  have hBT := junction_triple_budget J .source
  have hBS := junction_triple_budget J .target
  have hu := Finset.card_union_le
    ((tripleSitesAt J .source).image (fun x => (Placement.source,x)))
    ((tripleSitesAt J .target).image (fun x => (Placement.target,x)))
  have h1 := Finset.card_image_le (s := tripleSitesAt J .source)
    (f := fun x => (Placement.source,x))
  have h2 := Finset.card_image_le (s := tripleSitesAt J .target)
    (f := fun x => (Placement.target,x))
  change (tripleSites J).card ≤ _ at hu
  omega

/-- Under TwoBadTriples all possible exceptional sites lie at a single
remaining true triple. This is a statement about actual sites, not a
postulated finite residual or a count of freely chosen graph vertices. -/
theorem twoBad_unique_remaining_triple {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (H : TwoBadTriples D)
    (c d : Placement) (x y : Plane)
    (hx : TripleSite D c x) (hy : TripleSite D d y)
    (hnx : ¬ BadTriple D c x) (hny : ¬ BadTriple D d y) :
    (c,x) = (d,y) := by
  classical
  obtain ⟨a,b,p,q,hab,hp,hq⟩ := H
  have ha := (mem_tripleSites J a p).mpr hp.1
  have hb := (mem_tripleSites J b q).mpr hq.1
  have hc := (mem_tripleSites J c x).mpr hx
  have hd := (mem_tripleSites J d y).mpr hy
  by_contra hn
  have hpa : (a,p) ≠ (c,x) := by
    intro he
    cases Prod.mk.inj he with
    | intro h₁ h₂ => subst c; subst x; exact hnx hp
  have hpb : (a,p) ≠ (d,y) := by
    intro he
    cases Prod.mk.inj he with
    | intro h₁ h₂ => subst d; subst y; exact hny hp
  have hqa : (b,q) ≠ (c,x) := by
    intro he
    cases Prod.mk.inj he with
    | intro h₁ h₂ => subst c; subst x; exact hnx hq
  have hqb : (b,q) ≠ (d,y) := by
    intro he
    cases Prod.mk.inj he with
    | intro h₁ h₂ => subst d; subst y; exact hny hq
  have hsub : ({(a,p),(b,q),(c,x),(d,y)} : Finset (Placement × Plane)) ⊆ tripleSites J := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have hcard := Finset.card_le_card hsub
  have hmax := total_triple_budget J
  simp [hab,hpa,hpb,hqa,hqb,hn] at hcard
  omega


/-- Once the existence of the third triple is established, the port
budget is saturated in both placements. No component enumeration is used. -/
theorem three_triples_force_junction_counts {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (ht : 3 ≤ (tripleSites J).card) :
    (J.junctions .source).card = 3 ∧ (J.junctions .target).card = 2 := by
  classical
  have hT := source_junctions_ge_three J
  have hS := target_junctions_ge_two J
  have hBT := junction_triple_budget J .source
  have hBS := junction_triple_budget J .target
  have hu := Finset.card_union_le
    ((tripleSitesAt J .source).image (fun x => (Placement.source,x)))
    ((tripleSitesAt J .target).image (fun x => (Placement.target,x)))
  have h1 := Finset.card_image_le (s := tripleSitesAt J .source)
    (f := fun x => (Placement.source,x))
  have h2 := Finset.card_image_le (s := tripleSitesAt J .target)
    (f := fun x => (Placement.target,x))
  change (tripleSites J).card ≤ _ at hu
  omega

#print axioms three_triples_force_junction_counts

#print axioms actualStraightGraph
#print axioms straightAt_card_le_three
#print axioms source_junctions_ge_three
#print axioms total_triple_budget
#print axioms twoBad_unique_remaining_triple



/-! A stronger terminal obstruction: two cuts can meet at endpoints of
the second cut, but their union cannot carry four independent arms.
This avoids proving that an entire transported normal remains in one
original cut. Only actual containment in the seam union is necessary. -/

theorem short_arm_in_one_cut (a b : Arc) (N : ℝ → Plane) (hc : Continuous N)
    (hi : Function.Injective N)
    (hinter : a.carrier ∩ b.carrier ⊆ {b.start,b.finish})
    (hsub : ∀ t, 0 ≤ t → t ≤ 1 → N t ∈ a.carrier ∪ b.carrier) :
    ∃ ε : ℝ, 0<ε ∧ ε ≤ 1 ∧
      ((∀ t, 0 ≤ t → t ≤ ε → N t ∈ a.carrier) ∨
       (∀ t, 0 ≤ t → t ≤ ε → N t ∈ b.carrier)) := by
  let E : Set Plane := {b.start,b.finish} \ {N 0}
  have hE : E.Finite := ((Set.finite_singleton b.finish).insert b.start).subset (fun _ hz => hz.1)
  have hO : IsOpen (N ⁻¹' Eᶜ) := hE.isClosed.isOpen_compl.preimage hc
  have hzero : (0:ℝ) ∈ N ⁻¹' Eᶜ := by
    simp [E]
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hO 0 hzero
  let ε : ℝ := min (δ/2) 1
  have hε : 0<ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεδ : ε < δ := by
    have hh : ε ≤ δ/2 := min_le_left _ _
    linarith
  let U := N '' Set.Ioo (0:ℝ) ε
  have hU : IsConnected U := (isConnected_Ioo hε).image N hc.continuousOn
  have hUs : U ⊆ a.carrier ∪ b.carrier := by
    rintro _ ⟨t,ht,rfl⟩
    exact hsub t ht.1.le (ht.2.le.trans hε1)
  have hsep : ∀ z∈U, z∈a.carrier → z∈b.carrier → False := by
    rintro _ ⟨t,ht,rfl⟩ ha hb
    have hn : N t ≠ N 0 := fun he => (ne_of_gt ht.1) (hi he)
    have hball' : t ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
      exact ht.2.trans hεδ
    exact (hball hball') ⟨hinter ⟨ha,hb⟩,hn⟩
  have haC := (Gamma.arc_carrier_compact a).isClosed
  have hbC := (Gamma.arc_carrier_compact b).isClosed
  have hone : U ⊆ a.carrier ∨ U ⊆ b.carrier := by
    by_cases ha : U ⊆ a.carrier
    · exact Or.inl ha
    · right
      intro z hz
      rcases hUs hz with hza | hzb
      · by_contra hn
        obtain ⟨w,hw,hwa⟩ := Set.not_subset.mp ha
        have hwb := (hUs hw).resolve_left hwa
        obtain ⟨q,hq,hqa,hqb⟩ := isPreconnected_closed_iff.mp hU.isPreconnected
          a.carrier b.carrier haC hbC hUs ⟨z,hz,hza⟩ ⟨w,hw,hwb⟩
        exact hsep q hq hqa hqb
      · exact hzb
  have extend (A : Set Plane) (hA : IsClosed A) (hUA : U ⊆ A) :
      ∀ t, 0 ≤ t → t ≤ ε → N t ∈ A := by
    have hp : Set.Ioo (0:ℝ) ε ⊆ N ⁻¹' A := fun t ht => hUA ⟨t,ht,rfl⟩
    have hcl := closure_minimal hp (hA.preimage hc)
    rw [closure_Ioo (ne_of_lt hε)] at hcl
    exact fun t ht ht' => hcl ⟨ht,ht'⟩
  exact ⟨ε,hε,hε1,hone.imp (extend _ haC) (extend _ hbC)⟩

theorem three_indexed_arms_impossible {ι : Type*} (a : Arc) (x : Plane)
    (arms : ι → Arc) (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hstart : ∀ l, (arms l).start=x)
    (hmeet : ∀ l m, l ≠ m → ∀ y, y∈(arms l).carrier → y∈(arms m).carrier → y=x)
    (hi : (arms i).carrier ⊆ a.carrier)
    (hj : (arms j).carrier ⊆ a.carrier)
    (hk : (arms k).carrier ⊆ a.carrier) : False := by
  let f : Fin 3 → ι := ![i,j,k]
  have hf : Function.Injective f := by
    intro l m he
    fin_cases l <;> fin_cases m <;> simp_all [f,Ne.symm hij,Ne.symm hik,Ne.symm hjk]
  apply Gamma.arc_no_three_arms a x (arms ∘ f)
  · intro l
    exact hstart (f l)
  · intro l
    fin_cases l
    · exact hi
    · exact hj
    · exact hk
  · intro l m hne y hy hz
    exact hmeet _ _ (fun h => hne (hf h)) y hy hz

theorem four_arms_not_in_two_cuts (a b : Arc) (x : Plane) (arms : Fin 4 → Arc)
    (hstart : ∀ i, (arms i).start=x)
    (hmeet : ∀ i j, i ≠ j → ∀ y, y∈(arms i).carrier → y∈(arms j).carrier → y=x)
    (hinter : a.carrier ∩ b.carrier ⊆ {b.start,b.finish})
    (hsub : ∀ i, (arms i).carrier ⊆ a.carrier ∨ (arms i).carrier ⊆ b.carrier) : False := by
  classical
  let A := Finset.univ.filter (fun i : Fin 4 => (arms i).carrier ⊆ a.carrier)
  let B := Finset.univ.filter (fun i : Fin 4 => ¬ (arms i).carrier ⊆ a.carrier)
  have hA : ∀ i∈A, (arms i).carrier ⊆ a.carrier := fun i hi => (Finset.mem_filter.mp hi).2
  have hB : ∀ i∈B, (arms i).carrier ⊆ b.carrier := fun i hi =>
    (hsub i).resolve_left (Finset.mem_filter.mp hi).2
  have hcard : A.card+B.card=4 := by
    simpa [A,B] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 4))) (fun i => (arms i).carrier ⊆ a.carrier)
  have hcap (C : Finset (Fin 4)) (c : Arc)
      (hC : ∀ i∈C, (arms i).carrier ⊆ c.carrier) : C.card ≤ 2 := by
    by_contra! H
    obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp H
    exact three_indexed_arms_impossible c x arms i j k hij hik hjk hstart hmeet
      (hC i hi) (hC j hj) (hC k hk)
  have ha := hcap A a hA
  have hb := hcap B b hB
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp (show 1<B.card by omega)
  have hxA : x ∈ a.carrier := hA i hi (by rw [← hstart i]; exact Alpha.arc_start_mem _)
  have hxB : x ∈ b.carrier := hB j hj (by rw [← hstart j]; exact Alpha.arc_start_mem _)
  have hn := Gamma.arc_two_arms_not_endpoint b (arms j) (arms k) x
    (hstart j) (hstart k) (hB j hj) (hB k hk) (hmeet j k hjk)
  have hh := hinter ⟨hxA,hxB⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hh
  exact hh.elim hn.1 hn.2

theorem four_parametric_arms_not_in_two_cuts (a b : Arc) (x : Plane)
    (N : Fin 4 → ℝ → Plane)
    (hc : ∀ i, Continuous (N i)) (hi : ∀ i, Function.Injective (N i))
    (hstart : ∀ i, N i 0=x)
    (hinter : a.carrier ∩ b.carrier ⊆ {b.start,b.finish})
    (hmeet : ∀ i j, i ≠ j → ∀ r s, 0 ≤ r → r ≤ 1 → 0 ≤ s → s ≤ 1 →
      N i r=N j s → N i r=x)
    (hsub : ∀ i t, 0 ≤ t → t ≤ 1 → N i t∈a.carrier ∪ b.carrier) : False := by
  classical
  choose ε hε hε1 hcut using fun i =>
    short_arm_in_one_cut a b (N i) (hc i) (hi i) hinter (hsub i)
  let arms (i : Fin 4) := Gamma.lineArm (N i) (hc i) (hi i) 0 (ε i) (ne_of_lt (hε i))
  have hparam (i : Fin 4) {y : Plane} (hy : y∈(arms i).carrier) :
      ∃ r, 0 ≤ r ∧ r ≤ ε i ∧ y=N i r := by
    obtain ⟨r,hr,hr',he⟩ := Gamma.lineArm_between (N i) (hc i) (hi i) 0 (ε i) _ hy
    rw [min_eq_left (hε i).le] at hr
    rw [max_eq_right (hε i).le] at hr'
    exact ⟨r,hr,hr',he⟩
  apply four_arms_not_in_two_cuts a b x arms
  · intro i
    exact (Gamma.lineArm_start _ _ _ _ _ _).trans (hstart i)
  · intro i j hij y hy hz
    obtain ⟨r,hr,hr',he⟩ := hparam i hy
    obtain ⟨s,hs,hs',hf⟩ := hparam j hz
    rw [he]
    exact hmeet i j hij r s hr (hr'.trans (hε1 i)) hs (hs'.trans (hε1 j)) (he.symm.trans hf)
  · exact hinter
  · intro i
    rcases hcut i with h | h
    · left
      intro y hy
      obtain ⟨r,hr,hr',rfl⟩ := hparam i hy
      exact h r hr hr'
    · right
      intro y hy
      obtain ⟨r,hr,hr',rfl⟩ := hparam i hy
      exact h r hr hr'

/-- Actual internal piece boundaries belong to the union of the two
extracted cuts; no selected carrier or residual partition is used. -/
theorem internal_boundary_mem_cuts {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) {x : Plane} {i : Fin 3}
    (hx : x∈interior (outerRegion c)) (hi : x∈frontier (D.placed c i)) :
    x ∈ T.first.cut.arc.carrier ∪ T.second.cut.arc.carrier := by
  have hmem := Alpha.frontierPlacedSubset D c i hi
  by_cases H : ∃ j, j ≠ i ∧ x ∈ D.placed c j
  · obtain ⟨j,hji,hj⟩ := H
    exact Alpha.twoCuts_contact T hji.symm hmem hj
  · exfalso
    apply hi.2
    apply Alpha.unique_owner_interior hx hmem
    intro j hj h
    exact H ⟨j,hj,h⟩

theorem twoCuts_intersection_at_second_endpoints {X : Set Plane} {P : Fin 3 → Set Plane}
    (T : TwoCuts X P) :
    T.first.cut.arc.carrier ∩ T.second.cut.arc.carrier ⊆
      {T.second.cut.arc.start,T.second.cut.arc.finish} := by
  intro x hx
  by_contra hn
  exact Set.disjoint_left.mp (Gamma.actual_two_cut_interiors_disjoint Alpha.jordanPieceTopology T)
    hx.1 ⟨hx.2,hn⟩

#print axioms four_parametric_arms_not_in_two_cuts
#print axioms internal_boundary_mem_cuts
#print axioms twoCuts_intersection_at_second_endpoints



/-- An affine change of a real parameter preserves injectivity unless
its two endpoint parameters coincide. -/
theorem affine_param_injective (N : ℝ → Plane) (hi : Function.Injective N)
    (u w : ℝ) (hne : u ≠ w) :
    Function.Injective (fun r : ℝ => N (u+r*(w-u))) := by
  intro r s he
  have hh := hi he
  have hz : (r-s)*(w-u)=0 := by nlinarith only [hh]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne.symm))

/-- Crossing in the union of two sequential cuts is impossible, even if
neither crossing segment is assigned globally to one of the cuts. -/
theorem crossing_not_in_cut_union (a b : Arc) (N P : ℝ → Plane)
    (cN : Continuous N) (cP : Continuous P)
    (iN : Function.Injective N) (iP : Function.Injective P)
    (L M u v : ℝ) (hu : 0<u) (hu' : u<L) (hv : 0<v) (hv' : v<M)
    (he : N u=P v)
    (unique : ∀ r s : ℝ, N r=P s → r=u ∧ s=v)
    (hinter : a.carrier ∩ b.carrier ⊆ {b.start,b.finish})
    (hb : ∀ r, 0 ≤ r → r ≤ L → N r ∈ a.carrier ∪ b.carrier)
    (hc : ∀ r, 0 ≤ r → r ≤ M → P r ∈ a.carrier ∪ b.carrier) : False := by
  let A (r : ℝ) := N (u+r*(0-u))
  let B (r : ℝ) := N (u+r*(L-u))
  let C (r : ℝ) := P (v+r*(0-v))
  let E (r : ℝ) := P (v+r*(M-v))
  let F : Fin 4 → ℝ → Plane := ![A,B,C,E]
  have hAB (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
      (h : A r=B s) : A r=N u := by
    have hq := iN h
    change u+r*(0-u)=u+s*(L-u) at hq
    have hh : u+r*(0-u)=u := by
      nlinarith only [hq,mul_nonneg hr hu.le,mul_nonneg hs (sub_nonneg.mpr hu'.le)]
    change N (u+r*(0-u))=N u
    rw [hh]
  have hCE (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
      (h : C r=E s) : C r=N u := by
    have hq := iP h
    change v+r*(0-v)=v+s*(M-v) at hq
    have hh : v+r*(0-v)=v := by
      nlinarith only [hq,mul_nonneg hr hv.le,mul_nonneg hs (sub_nonneg.mpr hv'.le)]
    change P (v+r*(0-v))=N u
    rw [hh,he]
  have cross (r s : ℝ) (h : N r=P s) : N r=N u := by
    rw [(unique r s h).1]
  apply four_parametric_arms_not_in_two_cuts a b (N u) F
  · intro i
    fin_cases i
    · exact cN.comp (by fun_prop)
    · exact cN.comp (by fun_prop)
    · exact cP.comp (by fun_prop)
    · exact cP.comp (by fun_prop)
  · intro i
    fin_cases i
    · exact affine_param_injective N iN u 0 (ne_of_gt hu)
    · exact affine_param_injective N iN u L (ne_of_lt hu')
    · exact affine_param_injective P iP v 0 (ne_of_gt hv)
    · exact affine_param_injective P iP v M (ne_of_lt hv')
  · intro i
    fin_cases i <;> simp [F,A,B,C,E,he]
  · exact hinter
  · intro i j hij r s hr _hs hr' _hs' hij'
    fin_cases i <;> fin_cases j
    · contradiction
    · exact hAB r s hr hr' hij'
    · exact cross _ _ hij'
    · exact cross _ _ hij'
    · exact hij'.trans (hAB s r hr' hr hij'.symm)
    · contradiction
    · exact cross _ _ hij'
    · exact cross _ _ hij'
    · exact hij'.trans (cross _ _ hij'.symm)
    · exact hij'.trans (cross _ _ hij'.symm)
    · contradiction
    · exact hCE r s hr hr' hij'
    · exact hij'.trans (cross _ _ hij'.symm)
    · exact hij'.trans (cross _ _ hij'.symm)
    · exact hij'.trans (hCE s r hr' hr hij'.symm)
    · contradiction
  · intro i t ht ht'
    fin_cases i
    · change N (u+t*(0-u))∈a.carrier ∪ b.carrier
      apply hb <;> nlinarith only [mul_nonneg ht hu.le,mul_nonneg (sub_nonneg.mpr ht') hu.le,hu']
    · change N (u+t*(L-u))∈a.carrier ∪ b.carrier
      apply hb <;> nlinarith only [mul_nonneg ht (sub_nonneg.mpr hu'.le),
        mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hu'.le),hu]
    · change P (v+t*(0-v))∈a.carrier ∪ b.carrier
      apply hc <;> nlinarith only [mul_nonneg ht hv.le,mul_nonneg (sub_nonneg.mpr ht') hv.le,hv']
    · change P (v+t*(M-v))∈a.carrier ∪ b.carrier
      apply hc <;> nlinarith only [mul_nonneg ht (sub_nonneg.mpr hv'.le),
        mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hv'.le),hv]

/-- An actual equal- or unequal-length pair of normalized inward normals
is excluded by seam-union membership alone. In particular no proof that
each whole normal stays on a single original cut is required. -/
theorem actual_asymmetric_normal_union_impossible {D : Three} (I : Incidence D)
    (L M x t : ℝ) (hL : 0<L) (hM : 0<M)
    (hx : Gamma.baseNormal x L ∈ triangle)
    (ht : Gamma.leftNormal t M ∈ triangle)
    (hLM : 2*L+M > 2*Real.sqrt 3) (hML : L+2*M > 2*Real.sqrt 3)
    (hb : ∀ r, 0 ≤ r → r ≤ L → Gamma.baseNormal x r ∈
      I.source.first.cut.arc.carrier ∪ I.source.second.cut.arc.carrier)
    (hc : ∀ r, 0 ≤ r → r ≤ M → Gamma.leftNormal t r ∈
      I.source.first.cut.arc.carrier ∪ I.source.second.cut.arc.carrier) : False := by
  obtain ⟨u,v,hu,hu',hv,hv',he⟩ :=
    actual_asymmetric_normal_crossing L M x t hL hM hx ht hLM hML
  exact crossing_not_in_cut_union _ _ _ _
    (Gamma.baseNormal_continuous x) (Gamma.leftNormal_continuous t)
    (Gamma.baseNormal_injective x) (Gamma.leftNormal_injective t)
    L M u v hu hu' hv hv' he
    (fun r s hs => Gamma.normal_unique_intersection x t u v r s he hs)
    (twoCuts_intersection_at_second_endpoints I.source) hb hc

#print axioms actual_asymmetric_normal_union_impossible


/-! Height-scaled barycentric coordinates remove the need to transport
the entire actual dissection by a chosen triangle symmetry. The
coordinates are signed distances from the three side lines. -/

def heightBary (p : Plane) (i : Fin 3) : ℝ :=
  if i.val=0 then h-(h*p 0+p 1)/2
  else if i.val=1 then (h*p 0-p 1)/2
  else p 1

theorem heightBary_sum (p : Plane) : ∑ i : Fin 3, heightBary p i = h := by
  rw [Fin.sum_univ_three]
  norm_num [heightBary]
  ring

theorem heightBary_injective : Function.Injective heightBary := by
  intro p q he
  have h1 := congrFun he (1 : Fin 3)
  have h2 := congrFun he (2 : Fin 3)
  norm_num [heightBary] at h1 h2
  have hh : h*(p 0-q 0)=0 := by linarith only [h1,h2]
  have h0 := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (ne_of_gt h_pos))
  ext i
  fin_cases i
  · exact h0
  · exact h2

theorem heightBary_nonneg {p : Plane} (hp : p∈triangle) (i : Fin 3) :
    0 ≤ heightBary p i := by
  change 0 ≤ p 1 ∧ p 1 ≤ h*p 0 ∧ p 1 ≤ h*(2-p 0) at hp
  fin_cases i <;> norm_num [heightBary]
  all_goals linarith [hp.1,hp.2.1,hp.2.2]

theorem triangle_of_heightBary_nonneg {p : Plane}
    (hp : ∀ i, 0 ≤ heightBary p i) : p∈triangle := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  norm_num [heightBary] at h0 h1 h2
  change 0 ≤ p 1 ∧ p 1 ≤ h*p 0 ∧ p 1 ≤ h*(2-p 0)
  exact ⟨h2,by linarith,by linarith⟩

/-- Normal to the side opposite vertex i. The parameter is signed
Euclidean distance, with positive sign pointing into the triangle. -/
def sideNormal (i : Fin 3) (p : Plane) (r : ℝ) : Plane :=
  if i.val=0 then point (p 0-h*r/2) (p 1-r/2)
  else if i.val=1 then point (p 0+h*r/2) (p 1-r/2)
  else point (p 0) (p 1+r)

theorem sideNormal_heightBary (i j : Fin 3) (p : Plane) (r : ℝ) :
    heightBary (sideNormal i p r) j = heightBary p j + (if j=i then r else -r/2) := by
  have hh := congrArg (fun z : ℝ => z*r) h_sq
  fin_cases i <;> fin_cases j <;> norm_num [sideNormal,heightBary] <;> nlinarith only [hh]

theorem sideNormal_continuous (i : Fin 3) (p : Plane) : Continuous (sideNormal i p) := by
  fin_cases i <;> unfold sideNormal <;> norm_num <;>
    exact point_continuous (by fun_prop) (by fun_prop)

theorem sideNormal_injective (i : Fin 3) (p : Plane) : Function.Injective (sideNormal i p) := by
  intro r s he
  have hh := congrArg (fun q => heightBary q i) he
  rw [sideNormal_heightBary,sideNormal_heightBary] at hh
  simpa using hh

theorem sideNormal_dist_sq (i : Fin 3) (p : Plane) (r s : ℝ) :
    dist (sideNormal i p r) (sideNormal i p s)^2=(r-s)^2 := by
  rw [plane_dist_sq]
  have hh := congrArg (fun z : ℝ => z*(r-s)^2) h_sq
  fin_cases i <;> norm_num [sideNormal] <;> nlinarith only [hh]

theorem sideNormal_perpendicular (i : Fin 3) (p q : Plane) (r : ℝ)
    (hp : heightBary p i=0) (hq : heightBary q i=0) :
    dist (sideNormal i p r) q ^ 2 = dist p q ^ 2+r^2 := by
  rw [plane_dist_sq,plane_dist_sq]
  have hh := congrArg (fun z : ℝ => z*r^2) h_sq
  fin_cases i <;> norm_num [heightBary] at hp hq
  all_goals have ht := congrArg (fun z : ℝ => z*r) (hp.trans hq.symm)
  all_goals norm_num [sideNormal]
  all_goals nlinarith only [hh,ht]

theorem sideNormal_root_bounds (i j : Fin 3) (hij : i≠j) (p : Plane) (L : ℝ)
    (hp : heightBary p i=0) (he : sideNormal i p L∈triangle) :
    L/2 ≤ heightBary p j ∧ heightBary p j ≤ h-L/2 := by
  have hLo (k : Fin 3) : (if k=i then 0 else L/2) ≤ heightBary p k := by
    by_cases hk : k=i
    · subst k
      simp [hp]
    · have hh := heightBary_nonneg he k
      rw [sideNormal_heightBary,if_neg hk] at hh
      rw [if_neg hk]
      linarith
  have hLo' (k : Fin 3) (hk : k ≠ i) : L/2 ≤ heightBary p k := by
    simpa only [if_neg hk] using hLo k
  refine ⟨hLo' j hij.symm,?_⟩
  have hs := heightBary_sum p
  rw [Fin.sum_univ_three] at hs
  fin_cases i <;> fin_cases j
  · contradiction
  · have hk := hLo' 2 (by decide)
    change heightBary p 0 = 0 at hp
    change heightBary p 1 ≤ h-L/2
    change L/2 ≤ heightBary p 2 at hk
    linarith only [hs,hp,hk]
  · have hk := hLo' 1 (by decide)
    change heightBary p 0 = 0 at hp
    change heightBary p 2 ≤ h-L/2
    change L/2 ≤ heightBary p 1 at hk
    linarith only [hs,hp,hk]
  · have hk := hLo' 2 (by decide)
    change heightBary p 1 = 0 at hp
    change heightBary p 0 ≤ h-L/2
    change L/2 ≤ heightBary p 2 at hk
    linarith only [hs,hp,hk]
  · contradiction
  · have hk := hLo' 0 (by decide)
    change heightBary p 1 = 0 at hp
    change heightBary p 2 ≤ h-L/2
    change L/2 ≤ heightBary p 0 at hk
    linarith only [hs,hp,hk]
  · have hk := hLo' 1 (by decide)
    change heightBary p 2 = 0 at hp
    change heightBary p 0 ≤ h-L/2
    change L/2 ≤ heightBary p 1 at hk
    linarith only [hs,hp,hk]
  · have hk := hLo' 0 (by decide)
    change heightBary p 2 = 0 at hp
    change heightBary p 1 ≤ h-L/2
    change L/2 ≤ heightBary p 0 at hk
    linarith only [hs,hp,hk]
  · contradiction

theorem heightBary_eq_of_two {p q : Plane} {i j : Fin 3} (hij : i≠j)
    (hi : heightBary p i=heightBary q i) (hj : heightBary p j=heightBary q j) : p=q := by
  apply heightBary_injective
  funext k
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals try contradiction
  all_goals norm_num [heightBary] at hi hj ⊢
  all_goals linarith only [hi,hj]

/-- Symmetry-free version of asymmetric normal crossing, valid for
any two distinct sides of the original triangle. -/
theorem sideNormals_cross (i j : Fin 3) (hij : i≠j) (p q : Plane) (L M : ℝ)
    (hp : heightBary p i=0) (hq : heightBary q j=0)
    (he : sideNormal i p L∈triangle) (hf : sideNormal j q M∈triangle)
    (hLM : 2*L+M>2*h) (hML : L+2*M>2*h) :
    ∃ u v : ℝ, 0<u ∧ u<L ∧ 0<v ∧ v<M ∧ sideNormal i p u=sideNormal j q v := by
  obtain ⟨ha,ha'⟩ := sideNormal_root_bounds i j hij p L hp he
  obtain ⟨hb,hb'⟩ := sideNormal_root_bounds j i hij.symm q M hq hf
  let u := (4*heightBary q i-2*heightBary p j)/3
  let v := (4*heightBary p j-2*heightBary q i)/3
  refine ⟨u,v,by dsimp [u]; linarith,by dsimp [u]; linarith,
    by dsimp [v]; linarith,by dsimp [v]; linarith,?_⟩
  apply heightBary_eq_of_two hij
  · rw [sideNormal_heightBary,sideNormal_heightBary,if_pos rfl,if_neg hij,hp]
    dsimp [u,v]
    ring
  · rw [sideNormal_heightBary,sideNormal_heightBary,if_neg hij.symm,if_pos rfl,hq]
    dsimp [u,v]
    ring

theorem sideNormals_unique_intersection (i j : Fin 3) (hij : i≠j)
    (p q : Plane) (u v r s : ℝ)
    (he : sideNormal i p u=sideNormal j q v)
    (hf : sideNormal i p r=sideNormal j q s) : r=u ∧ s=v := by
  have e₁ := congrArg (fun z => heightBary z i) he
  have e₂ := congrArg (fun z => heightBary z j) he
  have f₁ := congrArg (fun z => heightBary z i) hf
  have f₂ := congrArg (fun z => heightBary z j) hf
  simp only [sideNormal_heightBary,if_neg hij,if_neg hij.symm,if_true] at e₁ e₂ f₁ f₂
  exact ⟨by linarith,by linarith⟩

theorem actual_sideNormals_union_impossible {D : Three} (I : Incidence D)
    (i j : Fin 3) (hij : i≠j) (p q : Plane) (L M : ℝ)
    (hp : heightBary p i=0) (hq : heightBary q j=0)
    (he : sideNormal i p L∈triangle) (hf : sideNormal j q M∈triangle)
    (hLM : 2*L+M>2*h) (hML : L+2*M>2*h)
    (hb : ∀ r, 0 ≤ r → r ≤ L → sideNormal i p r∈
      I.source.first.cut.arc.carrier ∪ I.source.second.cut.arc.carrier)
    (hc : ∀ r, 0 ≤ r → r ≤ M → sideNormal j q r∈
      I.source.first.cut.arc.carrier ∪ I.source.second.cut.arc.carrier) : False := by
  obtain ⟨u,v,hu,hu',hv,hv',heq⟩ := sideNormals_cross i j hij p q L M hp hq he hf hLM hML
  exact crossing_not_in_cut_union _ _ _ _ (sideNormal_continuous i p) (sideNormal_continuous j q)
    (sideNormal_injective i p) (sideNormal_injective j q) L M u v hu hu' hv hv' heq
    (fun r s hs => sideNormals_unique_intersection i j hij p q u v r s heq hs)
    (twoCuts_intersection_at_second_endpoints I.source) hb hc

#print axioms sideNormals_cross
#print axioms actual_sideNormals_union_impossible


theorem heightBary_continuous (i : Fin 3) : Continuous (fun p : Plane => heightBary p i) := by
  have h0 : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have h1 : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  fin_cases i <;> norm_num [heightBary] <;> fun_prop

theorem triangle_interior_of_heightBary_pos {p : Plane}
    (hp : ∀ i, 0<heightBary p i) : p ∈ interior triangle := by
  let U : Set Plane := ⋂ i : Fin 3, {q | 0<heightBary q i}
  have hU : IsOpen U := isOpen_iInter_of_finite (fun i =>
    isOpen_lt continuous_const (heightBary_continuous i))
  have hsub : U ⊆ triangle := by
    intro q hq
    apply triangle_of_heightBary_nonneg
    intro i
    exact le_of_lt (mem_iInter.mp hq i)
  exact hU.subset_interior_iff.mpr hsub (mem_iInter.mpr hp)

theorem sideNormal_interior (i : Fin 3) (p : Plane) (L r : ℝ)
    (hp : heightBary p i=0) (he : sideNormal i p L∈triangle)
    (hr : 0<r) (hr' : r<L) : sideNormal i p r∈interior triangle := by
  apply triangle_interior_of_heightBary_pos
  intro k
  rw [sideNormal_heightBary]
  by_cases hk : k=i
  · subst k
    simpa [hp] using hr
  · rw [if_neg hk]
    have hh := heightBary_nonneg he k
    rw [sideNormal_heightBary,if_neg hk] at hh
    linarith

/-- Full membership of a selected inward normal in the actual intrinsic
boundary implies its whole physical image belongs to the seam union.
The open points are internal and the endpoints follow by closedness. -/
theorem sideNormal_boundary_mem_cut_union {D : Three} (I : Incidence D)
    (owner i : Fin 3) (p : Plane) (L : ℝ) (hL : 0<L)
    (hp : heightBary p i=0)
    (hb : ∀ r, 0 ≤ r → r ≤ L → sideNormal i p r ∈ frontier (D.pieces owner)) :
    ∀ r, 0 ≤ r → r ≤ L → sideNormal i p r ∈
      I.source.first.cut.arc.carrier ∪ I.source.second.cut.arc.carrier := by
  have he : sideNormal i p L∈triangle :=
    Alpha.placedSubset D .source owner (Alpha.frontierPlacedSubset D .source owner (hb L hL.le le_rfl))
  let U := I.source.first.cut.arc.carrier ∪ I.source.second.cut.arc.carrier
  have hU : IsClosed U :=
    (Gamma.arc_carrier_compact _).isClosed.union (Gamma.arc_carrier_compact _).isClosed
  have hpre : Set.Ioo (0:ℝ) L ⊆ (sideNormal i p) ⁻¹' U := by
    intro r hr
    exact internal_boundary_mem_cuts (D := D) (c := .source) I.source
      (sideNormal_interior i p L r hp he hr.1 hr.2) (hb r hr.1.le hr.2.le)
  have hcl := closure_minimal hpre (hU.preimage (sideNormal_continuous i p))
  rw [closure_Ioo (ne_of_lt hL)] at hcl
  exact fun r hr hr' => hcl ⟨hr,hr'⟩

theorem equalAreaSide_three_gt_two_height : 3*equalAreaSide>2*h := by
  have hh : 2/h < equalAreaSide := Gamma.side_gt_two_div_height
  have hm := (div_lt_iff₀ h_pos).mp hh
  have hx := mul_lt_mul_of_pos_right hm h_pos
  have hs := congrArg (fun z : ℝ => z*equalAreaSide) h_sq
  nlinarith only [hx,hs]

/-- Final geometry bridge: two actual whole normals of length a on
different triangle sides cannot belong to the boundaries of any two
owners, even the same owner. No cut assignment or symmetry choice. -/
theorem actual_equal_normals_boundary_impossible {D : Three} (I : Incidence D)
    (owner₁ owner₂ i j : Fin 3) (hij : i≠j) (p q : Plane)
    (hp : heightBary p i=0) (hq : heightBary q j=0)
    (hb : ∀ r, 0 ≤ r → r ≤ equalAreaSide →
      sideNormal i p r ∈ frontier (D.pieces owner₁))
    (hc : ∀ r, 0 ≤ r → r ≤ equalAreaSide →
      sideNormal j q r ∈ frontier (D.pieces owner₂)) : False := by
  have ha : 0<equalAreaSide := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))
  have he : sideNormal i p equalAreaSide∈triangle :=
    Alpha.placedSubset D .source owner₁
      (Alpha.frontierPlacedSubset D .source owner₁ (hb _ ha.le le_rfl))
  have hf : sideNormal j q equalAreaSide∈triangle :=
    Alpha.placedSubset D .source owner₂
      (Alpha.frontierPlacedSubset D .source owner₂ (hc _ ha.le le_rfl))
  have hh := equalAreaSide_three_gt_two_height
  exact actual_sideNormals_union_impossible I i j hij p q _ _ hp hq he hf
    (by linarith) (by linarith)
    (sideNormal_boundary_mem_cut_union I owner₁ i p _ ha hp hb)
    (sideNormal_boundary_mem_cut_union I owner₂ j q _ ha hq hc)

#print axioms actual_equal_normals_boundary_impossible

end CurvedDudeney.Eta
