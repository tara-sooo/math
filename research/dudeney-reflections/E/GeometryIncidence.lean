import Mathlib

/-! Round 8: incidence-level geometry interface. Edges are actual material
corner occurrences, not just pairs of physical vertices; parallel occurrences
are retained. The input local angle/degree and piece turning laws are explicit.
-/
namespace DudeneyReflections.E.Round8
open Set
open scoped BigOperators Sym2

theorem fiber_sum {V E G : Type*} [Fintype V] [Fintype E]
    [AddCommMonoid G] [DecidableEq V] (f : E → V) (w : E → G) :
    (∑ v, ∑ e ∈ Finset.univ with f e=v, w e) = ∑ e, w e :=
  Finset.sum_fiberwise Finset.univ f w

/-- One component: sum actual true-corner defect weights, scaled by 2n,
over the two placements. The local angle sums are the sole premise. -/
theorem incidence_angle_balance {P S E : Type*}
    [Fintype P] [Fintype S] [Fintype E] [DecidableEq P] [DecidableEq S]
    (src : E → P) (dst : E → S) (w : E → ℝ) (n : ℕ)
    (p t : P → ℕ) (q s : S → ℕ)
    (hp : ∀ v, (∑ e ∈ Finset.univ with src e=v, w e) =
      (n : ℝ)*(2*p v)+4*t v)
    (hs : ∀ v, (∑ e ∈ Finset.univ with dst e=v, w e) =
      (n : ℝ)*(2*q v)+(n : ℝ)*s v) :
    4*(∑ v, t v)+n*(2*(∑ v, p v))=n*(2*(∑ v, q v)+(∑ v, s v)) := by
  have hP := fiber_sum src w
  have hS := fiber_sum dst w
  simp_rw [hp,Finset.sum_add_distrib,← Finset.mul_sum] at hP
  simp_rw [hs,Finset.sum_add_distrib,← Finset.mul_sum] at hS
  have he : (4:ℝ)*(∑ v, (t v : ℝ))+(n:ℝ)*(2*(∑ v,(p v:ℝ))) =
      (n:ℝ)*(2*(∑ v,(q v:ℝ))+(∑ v,(s v:ℝ))) := by
    linear_combination hP-hS
  exact_mod_cast he

/-- Use the simple graph obtained by forgetting parallel edges ONLY to
prove connectivity's edge lower bound. The original occurrences are
retained in all incidence sums and the cycle rank. -/
def cornerGraph {P S E : Type*} (src : E → P) (dst : E → S) :
    SimpleGraph (P ⊕ S) :=
  SimpleGraph.fromEdgeSet (Set.range fun e : E => s(Sum.inl (src e),Sum.inr (dst e)))

theorem corner_graph_rank {P S E : Type*} [Fintype P] [Fintype S] [Fintype E]
    (src : E → P) (dst : E → S) (hconn : (cornerGraph src dst).Connected) :
    Fintype.card P+Fintype.card S ≤ Fintype.card E+1 := by
  classical
  let G := cornerGraph src dst
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have hsub : G.edgeSet ⊆ Set.range (fun e : E =>
      s(Sum.inl (src e),Sum.inr (dst e))) := by
    change (cornerGraph src dst).edgeSet ⊆ _
    rw [cornerGraph, SimpleGraph.edgeSet_fromEdgeSet]
    exact sdiff_subset
  have hx : ∀ e : G.edgeSet, ∃ i : E,
      s(Sum.inl (src i),Sum.inr (dst i))=e.1 := fun e => hsub e.2
  choose f hf using hx
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    rw [← hf x, ← hf y, he]
  have hcard := Fintype.card_le_of_injective f hinj
  have hc : G.Connected := hconn
  have hr := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Nat.card_eq_fintype_card] at hr
  exact hr.trans (Nat.add_le_add_right hcard 1)

/-- Degree sums and the local degree identities imply the component Euler
resource identity. beta is now computed from actual corner occurrences
and actual physical vertices, not supplied as an arbitrary count. -/
theorem incidence_cycle_identity {P S E : Type*}
    [Fintype P] [Fintype S] [Fintype E] [DecidableEq P] [DecidableEq S]
    (src : E → P) (dst : E → S)
    (p t bp fp : P → ℕ) (q s bs fs : S → ℕ)
    (hp : ∀ v, (Finset.univ.filter fun e => src e=v).card+t v+bp v+fp v=p v+2)
    (hs : ∀ v, (Finset.univ.filter fun e => dst e=v).card+s v+bs v+fs v=q v+2)
    (hconn : (cornerGraph src dst).Connected) :
    let beta := Fintype.card E+1-(Fintype.card P+Fintype.card S)
    2*beta+(∑ v,t v)+(∑ v,s v)+(∑ v,bp v)+(∑ v,bs v)+(∑ v,fp v)+(∑ v,fs v)
      =(∑ v,p v)+(∑ v,q v)+2 := by
  have hP := Finset.sum_congr rfl (fun v (_ : v ∈ Finset.univ) => hp v)
  have hS := Finset.sum_congr rfl (fun v (_ : v ∈ Finset.univ) => hs v)
  have hDP : (∑ v : P, (Finset.univ.filter fun e => src e=v).card)=Fintype.card E := by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.card_univ] using
      fiber_sum src (fun _ => (1:ℕ))
  have hDS : (∑ v : S, (Finset.univ.filter fun e => dst e=v).card)=Fintype.card E := by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.card_univ] using
      fiber_sum dst (fun _ => (1:ℕ))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at hP hS
  rw [hDP] at hP
  rw [hDS] at hS
  have hconn' := corner_graph_rank src dst hconn
  dsimp
  omega

/-- Corner-free component with no degree-one/zero vertex has positive
cycle rank. Parallel edges are included in each degree. -/
theorem corner_free_cycle {P S E : Type*}
    [Fintype P] [Fintype S] [Fintype E] [DecidableEq P] [DecidableEq S]
    (src : E → P) (dst : E → S)
    (hp : ∀ v, 2≤(Finset.univ.filter fun e => src e=v).card)
    (hs : ∀ v, 2≤(Finset.univ.filter fun e => dst e=v).card) :
    1≤Fintype.card E+1-(Fintype.card P+Fintype.card S) := by
  have hP := Finset.sum_le_sum (s := Finset.univ) (fun v (_ : v ∈ Finset.univ) => hp v)
  have hS := Finset.sum_le_sum (s := Finset.univ) (fun v (_ : v ∈ Finset.univ) => hs v)
  have hDP : (∑ v : P, (Finset.univ.filter fun e => src e=v).card)=Fintype.card E := by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.card_univ] using
      fiber_sum src (fun _ => (1:ℕ))
  have hDS : (∑ v : S, (Finset.univ.filter fun e => dst e=v).card)=Fintype.card E := by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.card_univ] using
      fiber_sum dst (fun _ => (1:ℕ))
  rw [hDP] at hP
  rw [hDS] at hS
  simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at hP hS
  omega

/-- Alternative to planar Euler for the resource sum. Each piece's signed
turning angle sum is 2 in units of pi; the local defect sum is resource
plus the exterior turn of the target, also 2. Only the simple-polygon
turning theorem is needed in addition to local geometry. -/
theorem resource_from_turns {V E K : Type*}
    [Fintype V] [Fintype E] [Fintype K] [DecidableEq V] [DecidableEq K]
    (atVertex : E → V) (owner : E → K) (w : E → ℝ) (r : V → ℕ)
    (d : V → ℝ)
    (hv : ∀ v, (∑ e ∈ Finset.univ with atVertex e=v, w e)=(r v:ℝ)+d v)
    (hk : ∀ j, (∑ e ∈ Finset.univ with owner e=j, w e)=2)
    (hd : ∑ v,d v=2) :
    (∑ v,r v)=2*(Fintype.card K-1) := by
  have hV := fiber_sum atVertex w
  have hK := fiber_sum owner w
  simp_rw [hv,Finset.sum_add_distrib,hd] at hV
  simp_rw [hk,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hK
  have he : (∑ v,(r v:ℝ))+2=2*(Fintype.card K:ℝ) := by
    linear_combination hV-hK
  have hn : (∑ v,r v)+2=2*Fintype.card K := by exact_mod_cast he
  omega

/-- Arc packing via incidence double counting. Each actual closed arc
has at most two target corners; each unsplit corner is counted once,
each split one twice. Arc extraction/owner continuity is separate. -/
theorem arc_incidence_packing {J C E : Type*} [Fintype J] [Fintype C] [Fintype E]
    [DecidableEq J] [DecidableEq C]
    (arc : E → J) (corner : E → C) (split : C → ℕ)
    (hcard : Fintype.card C=4)
    (ha : ∀ j, (Finset.univ.filter fun e => arc e=j).card≤2)
    (hc : ∀ c, (Finset.univ.filter fun e => corner e=c).card=1+split c) :
    4+(∑ c,split c)≤2*Fintype.card J := by
  have hA := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => ha j)
  have hC := Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) => hc c)
  have hDA : (∑ j : J, (Finset.univ.filter fun e => arc e=j).card)=Fintype.card E := by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.card_univ] using
      fiber_sum arc (fun _ => (1:ℕ))
  have hDC : (∑ c : C, (Finset.univ.filter fun e => corner e=c).card)=Fintype.card E := by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.card_univ] using
      fiber_sum corner (fun _ => (1:ℕ))
  rw [hDA] at hA
  rw [hDC] at hC
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,hcard] at hA hC
  omega

/-- The boundary-owner obstruction does not require a Jordan-curve
theorem. The known target frontier already separates its interior
from the exterior. Actual connected complement is essential. -/
theorem boundary_owner_impossible {X : Type*} [TopologicalSpace X]
    (K P Q : Set X) (hK : IsClosed K) (hext : Kᶜ.Nonempty)
    (hP : P ⊆ K) (hQ : Q ⊆ K)
    (hreg : closure (interior P)=P)
    (hconn : IsPreconnected Pᶜ)
    (hne : (interior Q).Nonempty)
    (hdis : Disjoint (interior P) (interior Q)) :
    ¬ frontier K ⊆ P := by
  intro hfront
  obtain ⟨x,hx⟩ := hne
  have hxn : x∉P := by
    intro hxP
    rw [← hreg] at hxP
    obtain ⟨z,hzQ,hzP⟩ := mem_closure_iff.1 hxP (interior Q) isOpen_interior hx
    exact Set.disjoint_left.mp hdis hzP hzQ
  have hsub : Pᶜ ⊆ interior K ∪ Kᶜ := by
    intro y hy
    by_cases hk : y∈K
    · apply Or.inl
      by_contra hni
      exact hy (hfront ⟨subset_closure hk,hni⟩)
    · exact Or.inr hk
  obtain ⟨y,hy⟩ := hext
  have hya : y∈Pᶜ := fun h => hy (hP h)
  obtain ⟨z,_,hz⟩ := hconn (interior K) (Kᶜ) isOpen_interior hK.isOpen_compl hsub
    ⟨x,hxn,interior_mono hQ hx⟩ ⟨y,hya,hy⟩
  exact hz.2 (interior_subset hz.1)

/-- Flat sectors contribute zero signed turning charge. This is why
they are omitted from the VD graph but not from physical angle sums. -/
theorem omit_flat_defect {I : Type*} [Fintype I] (a : I → ℝ) [DecidablePred (fun i => a i ≠ 1)] :
    (∑ i ∈ Finset.univ.filter (fun i => a i ≠ 1), (1-a i)) =
      ∑ i, (1-a i) := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : a i=1 <;> simp [h]

/-- In units of pi, the local charge is the number of sectors
minus the available angle. The flat-omission lemma handles the true
corner subset without changing this sum. -/
theorem local_defect {I : Type*} [Fintype I] (a : I → ℝ) (A : ℝ)
    (h : ∑ i, a i=A) :
    (∑ i, (1-a i))=(Fintype.card I:ℝ)-A := by
  rw [Finset.sum_sub_distrib,h]
  simp

theorem local_source_corner_charge (n : ℕ) (hn : 0<n) (r : ℕ)
    (d A : ℝ) (hd : d=(r:ℝ)+1) (ha : A=1-2/(n:ℝ)) :
    2*(n:ℝ)*(d-A)=(n:ℝ)*(2*r)+4 := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [hd,ha]
  field_simp [hn'] ; ring

theorem local_square_corner_charge (n r : ℕ) (d A : ℝ)
    (hd : d=(r:ℝ)+1) (ha : A=1/2) :
    2*(n:ℝ)*(d-A)=(n:ℝ)*(2*r)+(n:ℝ) := by rw [hd,ha]; ring

theorem local_cc_from_classification (d cv rf fl C F : ℕ)
    (hd : 3≤d) (ht : d=cv+rf+fl)
    (h : (rf=0 ∧ fl=0 ∧ C=1 ∧ F=0) ∨
      (rf=1 ∧ fl=0 ∧ C=0 ∧ F=0) ∨
      (rf=0 ∧ fl=1 ∧ C=0 ∧ F=1)) :
    cv=rf+(d-2)+2*C+F := by omega


/-- Finite line arrangement: near a point, inactive halfplane tests
are constant and active tests are homogeneous in the displacement.
This is the local analytic core of A34.2, before circular sector sorting. -/
theorem finite_halfplane_local {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : I → E →L[ℝ] ℝ) (b : I → ℝ) (x : E) :
    ∃ ε > 0, ∀ y ∈ Metric.ball x ε, ∀ i,
      L i y ≤ b i ↔ L i x < b i ∨ (L i x=b i ∧ L i (y-x)≤0) := by
  classical
  let U : I → Set E := fun i =>
    if L i x < b i then {y | L i y < b i}
    else if b i < L i x then {y | b i < L i y} else Set.univ
  have hO : IsOpen (⋂ i, U i) := by
    apply isOpen_iInter_of_finite
    intro i
    dsimp [U]
    split_ifs
    · exact isOpen_lt (L i).continuous continuous_const
    · exact isOpen_lt continuous_const (L i).continuous
    · exact isOpen_univ
  have hx : x∈⋂ i,U i := by
    apply mem_iInter.mpr
    intro i
    dsimp [U]
    split_ifs <;> simp_all
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO x hx
  refine ⟨ε,hε,?_⟩
  intro y hy i
  have hmem := mem_iInter.mp (hball hy) i
  rcases lt_trichotomy (L i x) (b i) with hlt|heq|hgt
  · have hly : L i y < b i := by simpa [U,hlt] using hmem
    constructor
    · intro _
      exact Or.inl hlt
    · intro _
      exact hly.le
  · rw [map_sub,heq]
    simp
  · have hly : b i < L i y := by simpa [U,not_lt.mpr hgt.le,hgt] using hmem
    have hne : L i x≠b i := ne_of_gt hgt
    simp [not_le.mpr hly,not_lt.mpr hgt.le,hne]

/-- For a supporting line through x, the side test is independent of
positive distance along the direction. -/
theorem active_halfplane_ray {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (b : ℝ) (x v : E) (t : ℝ)
    (h : L x=b) (ht : 0<t) :
    L (x+t • v)≤b ↔ L v≤0 := by
  rw [map_add,map_smul,h]
  simp only [smul_eq_mul]
  constructor
  · intro hh
    have hmul : t*L v≤0 := by linarith
    by_contra! hpos
    exact (not_lt_of_ge hmul) (mul_pos ht hpos)
  · intro hv
    have hh := mul_nonpos_of_nonneg_of_nonpos ht.le hv
    linarith

/-- A37.1 strip construction: any x has an integer-period representative
in a closed interval of length b. -/
theorem strip_representative (u x b : ℝ) (hb : 0<b) :
    ∃ j : ℤ, u≤x+(j:ℝ)*b ∧ x+(j:ℝ)*b≤u+b := by
  let j := ⌈(u-x)/b⌉
  have hlo := Int.le_ceil ((u-x)/b)
  have hhi := Int.ceil_lt_add_one ((u-x)/b)
  have hl : (u-x)≤(j:ℝ)*b := (div_le_iff₀ hb).mp hlo
  have hu : (j:ℝ)*b<((u-x)/b+1)*b := mul_lt_mul_of_pos_right hhi hb
  have he : ((u-x)/b+1)*b=u-x+b := by field_simp
  rw [he] at hu
  exact ⟨j,by linarith,by linarith⟩

/-- Distinct integer strip translates have disjoint strict slice
interiors. This is the finite overlap check in A37.1. -/
theorem strip_interior_unique (u x b : ℝ) (hb : 0<b) (j l : ℤ)
    (hj : u<x+(j:ℝ)*b ∧ x+(j:ℝ)*b<u+b)
    (hl : u<x+(l:ℝ)*b ∧ x+(l:ℝ)*b<u+b) : j=l := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hz : j+1≤l := by omega
    have hz' : (j:ℝ)+1≤(l:ℝ) := by exact_mod_cast hz
    have hm := mul_le_mul_of_nonneg_right hz' hb.le
    nlinarith [hj.1,hl.2]
  · have hz : l+1≤j := by omega
    have hz' : (l:ℝ)+1≤(j:ℝ) := by exact_mod_cast hz
    have hm := mul_le_mul_of_nonneg_right hz' hb.le
    nlinarith [hl.1,hj.2]


/-- Unique ownership on a connected boundary arc, with finitely many
closed pieces. No parametrization or local-constant function is needed
once the geometric uniqueness of the owner is proved. -/
theorem connected_unique_owner {I X : Type*} [Fintype I] [TopologicalSpace X]
    (D : Set X) (P : I → Set X) (hD : IsConnected D)
    (hclosed : ∀ i, IsClosed (P i))
    (hcover : D ⊆ ⋃ i,P i)
    (hunique : ∀ x ∈ D, ∀ i j, x∈P i → x∈P j → i=j) :
    ∃ i,D⊆P i := by
  classical
  obtain ⟨x,hx⟩ := hD.nonempty
  obtain ⟨i,hxi⟩ := mem_iUnion.mp (hcover hx)
  let U := ⋃ j : {j : I // j≠i}, P j.1
  have hU : IsClosed U := isClosed_iUnion_of_finite (fun j => hclosed j.1)
  have hnot : ∀ y ∈ D, y∈P i → y∉U := by
    intro y hy hyp hyu
    obtain ⟨j,hj⟩ := mem_iUnion.mp hyu
    exact j.2 (hunique y hy j.1 i hj hyp)
  have hsub : D⊆Uᶜ∪(P i)ᶜ := by
    intro y hy
    by_cases hp : y∈P i
    · exact Or.inl (hnot y hy hp)
    · exact Or.inr hp
  refine ⟨i,?_⟩
  intro y hy
  by_contra hny
  obtain ⟨z,hz,hzu,hzp⟩ := hD.isPreconnected Uᶜ (P i)ᶜ
    hU.isOpen_compl (hclosed i).isOpen_compl hsub
    ⟨x,hx,hnot x hx hxi⟩ ⟨y,hy,hny⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover hz)
  by_cases he : j=i
  · exact hzp (he ▸ hj)
  · exact hzu (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)

/-- The topological part of the two-root lemma: any connected subset
dense in the target frontier cannot have unique ownership when there
are at least two nonempty regular pieces with connected complements.
The actual cyclic boundary parametrization supplies the connected
dense set if zero or one root is removed. -/
theorem no_connected_dense_unique_boundary {I X : Type*}
    [Fintype I] [Nontrivial I] [TopologicalSpace X]
    (K D : Set X) (P : I → Set X)
    (hK : IsClosed K) (hext : Kᶜ.Nonempty)
    (hD : IsConnected D) (hdense : frontier K⊆closure D)
    (hsub : ∀ i,P i⊆K) (hclosed : ∀ i,IsClosed (P i))
    (hreg : ∀ i,closure (interior (P i))=P i)
    (hconn : ∀ i,IsPreconnected (P i)ᶜ)
    (hne : ∀ i,(interior (P i)).Nonempty)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (hcover : D⊆⋃ i,P i)
    (hunique : ∀ x ∈ D, ∀ i j, x∈P i → x∈P j → i=j) : False := by
  obtain ⟨i,hi⟩ := connected_unique_owner D P hD hclosed hcover hunique
  obtain ⟨j,hj⟩ := exists_ne i
  have hfront : frontier K⊆P i := hdense.trans (closure_minimal hi (hclosed i))
  exact boundary_owner_impossible K (P i) (P j) hK hext (hsub i) (hsub j)
    (hreg i) (hconn i) (hne j) (hdis hj.symm) hfront


#print axioms fiber_sum
#print axioms incidence_angle_balance
#print axioms corner_graph_rank
#print axioms incidence_cycle_identity
#print axioms corner_free_cycle
#print axioms resource_from_turns
#print axioms arc_incidence_packing
#print axioms boundary_owner_impossible
#print axioms omit_flat_defect
#print axioms local_defect
#print axioms local_source_corner_charge
#print axioms local_square_corner_charge
#print axioms local_cc_from_classification
#print axioms finite_halfplane_local
#print axioms active_halfplane_ray
#print axioms strip_representative
#print axioms strip_interior_unique
#print axioms connected_unique_owner
#print axioms no_connected_dense_unique_boundary
/-! Round 11: exact boundary-root and arc-count consumers.
The geometric producer supplies a cyclic exterior edge list and
the actual arc/corner incidences. -/

/-- A permutation of boundary intervals cannot have just one owner
change. The difference of an owner indicator telescopes without
any choice of orientation or enumeration of ordinary bends. -/
theorem two_owner_changes {J K : Type*} [Fintype J] [DecidableEq J] [DecidableEq K]
    (next : Equiv.Perm J) (label : J → K)
    (hne : ∃ j,label (next j) ≠ label j) :
    2 ≤ (Finset.univ.filter fun j => label (next j) ≠ label j).card := by
  classical
  obtain ⟨x,hx⟩ := hne
  by_contra hn
  have hcard : (Finset.univ.filter fun j => label (next j) ≠ label j).card ≤ 1 := by omega
  have hsame (j : J) (hj : j ≠ x) : label (next j)=label j := by
    by_contra he
    exact hj (Finset.card_le_one.mp hcard j (by simp [he]) x (by simp [hx]))
  let w : J → ℤ := fun j => if label j=label x then 1 else 0
  have he : (∑ j,w (next j))=∑ j,w j := Equiv.sum_comp next w
  have hz : (∑ j,(w j-w (next j)))=0 := by
    rw [Finset.sum_sub_distrib,he,sub_self]
  have hone : (∑ j,(w j-w (next j)))=1 := by
    rw [Finset.sum_eq_single x]
    · simp [w,hx]
    · intro j _ hj
      simp [w,hsame j hj]
    · simp
  omega

/-- A nonconstant labeling of a single cyclic boundary necessarily
has a change; this supplies the premise of two_owner_changes. -/
theorem cyclic_nonconstant_change {J K : Type*} (next : Equiv.Perm J) (label : J → K)
    (hcycle : ∀ a b,∃ m : ℕ,(next^[m]) a=b)
    (hne : ∃ a b,label a ≠ label b) :
    ∃ j,label (next j) ≠ label j := by
  by_contra hn
  have h (j : J) : label (next j)=label j := by
    by_contra hj
    exact hn ⟨j,hj⟩
  obtain ⟨a,b,hab⟩ := hne
  obtain ⟨m,hm⟩ := hcycle a b
  have hi (m : ℕ) : label ((next^[m]) a)=label a := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply',h,ih]
  exact hab ((hi m).symm.trans (congrArg label hm))

/-- Opposite square corners have the same parity, and parity is
injective on any set of distinct corners containing no opposites. -/
theorem square_arc_fiber_two {J E : Type*} [Fintype E] [DecidableEq J]
    (arc : E → J) (corner : E → Fin 4)
    (hinj : ∀ e f,arc e=arc f → corner e=corner f → e=f)
    (hopp : ∀ e f,arc e=arc f → (corner e).val%2=(corner f).val%2 → corner e=corner f)
    (j : J) :
    (Finset.univ.filter fun e => arc e=j).card ≤ 2 := by
  classical
  let f : {e // arc e=j} → Fin 2 := fun e => ⟨(corner e.1).val%2,Nat.mod_lt _ (by decide)⟩
  have hi : Function.Injective f := by
    intro e g he
    have hpar : (corner e.1).val%2=(corner g.1).val%2 := congrArg Fin.val he
    have hArc : arc e.1=arc g.1 := e.2.trans g.2.symm
    exact Subtype.ext (hinj e.1 g.1 hArc (hopp e.1 g.1 hArc hpar))
  have h := Fintype.card_le_of_injective f hi
  rwa [Fintype.card_subtype,Fintype.card_fin] at h

#print axioms two_owner_changes
#print axioms cyclic_nonconstant_change
#print axioms square_arc_fiber_two

end DudeneyReflections.E.Round8
