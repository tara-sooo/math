import CurvedDudeney.Eta.EnumerationFree.Square
import CurvedDudeney.EnumerationFree.FiniteGraph

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Eta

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
      {x : Plane // x ∈ straightSites F .target} where
  left p := ⟨physical .source p.val,Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩⟩
  right p := ⟨physical .target p.val,Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩⟩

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
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    exact Beta.physical_owner_injective c he (hp'.trans hq'.symm)
  have hsub : (straightAt F c x).image IntrinsicPoint.owner ⊆ actualOwners D c x := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    have he := (Finset.mem_filter.mp hp).2
    rw [← he]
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
  · fin_cases k <;> norm_num [triangleSidePoint] <;> ring

theorem triangleSidePoint_endpoints (k : Fin 3) :
    ∃ i j : Fin 3, i ≠ j ∧ triangleSidePoint k 0 = Alpha.triangleCorner i ∧
      triangleSidePoint k 1 = Alpha.triangleCorner j := by
  fin_cases k
  · refine ⟨0,1,by decide,?_,?_⟩
    all_goals ext l <;> fin_cases l <;> norm_num [triangleSidePoint,Alpha.triangleCorner,h]
  · refine ⟨0,2,by decide,?_,?_⟩
    all_goals ext l <;> fin_cases l <;> norm_num [triangleSidePoint,Alpha.triangleCorner,h]
  · refine ⟨1,2,by decide,?_,?_⟩
    all_goals ext l <;> fin_cases l <;> norm_num [triangleSidePoint,Alpha.triangleCorner,h]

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
  simp [Finset.card_insert_of_notMem,hab,hpa,hpb,hqa,hqb,hn] at hcard
  omega

#print axioms actualStraightGraph
#print axioms straightAt_card_le_three
#print axioms source_junctions_ge_three
#print axioms total_triple_budget
#print axioms twoBad_unique_remaining_triple


end CurvedDudeney.Eta
