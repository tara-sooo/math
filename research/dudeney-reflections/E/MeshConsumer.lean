import Mathlib
import FiniteParity
import GeometryIncidence
import ResourceBounds

/-! Round 11: downstream consumer of the actual mesh and intrinsic
corner correspondence. Imports the verified definitions, no copied
ResourceData or independent arithmetic proof. The true-vertex
component partition is supplied by the finite VD extraction. -/
namespace DudeneyReflections.E.Round11
open DudeneyReflections.E.Round7
open DudeneyReflections.E.Round8
open DudeneyReflections.E.Round9
open scoped BigOperators

theorem sum_restrict_zero {V G : Type*} [Fintype V] [AddCommMonoid G]
    (keep : V → Prop) [DecidablePred keep] (f : V → G)
    (hz : ∀ v,¬keep v → f v=0) :
    (∑ v : {v // keep v}, f v.1)=∑ v,f v := by
  classical
  have he := Fintype.sum_subtype_add_sum_subtype keep f
  have h0 : (∑ v : {v // ¬keep v}, f v.1)=0 :=
    Finset.sum_eq_zero (fun v _ => hz v.1 v.2)
  rw [h0,add_zero] at he
  exact he

theorem componentSum_subtype {V I : Type*} [Fintype V] [DecidableEq I]
    (c : V → I) (f : V → ℕ) (i : I) :
    componentSum c f i=∑ v : {v // c v=i}, f v.1 := by
  classical
  unfold componentSum
  rw [Finset.sum_filter]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v => c v=i)]
  have h0 : (∑ v : {v // c v ≠ i}, if c v.1=i then f v.1 else 0)=0 :=
    Finset.sum_eq_zero (fun v _ => if_neg v.2)
  rw [h0,add_zero]
  apply Finset.sum_congr rfl
  intro v _
  exact if_pos v.2

/-- Restrict a physical incidence sum to a component. A corner
occurrence with the given endpoint necessarily belongs to it. -/
theorem restricted_fiber_sum {V E G : Type*} [Fintype E] [DecidableEq V]
    [AddCommMonoid G] (src : E → V) (v : V) (keep : E → Prop)
    [DecidablePred keep] (w : E → G)
    (h : ∀ e,src e=v → keep e) :
    (∑ e : {e // keep e} , if src e.1=v then w e.1 else 0)=
      ∑ e : E, if src e=v then w e else 0 := by
  apply sum_restrict_zero
  intro e he
  exact if_neg (fun hv => he (h e hv))

def compSrc {P E I : Type*} (src : E → P) (cp : P → I) (i : I) :
    {e // cp (src e)=i} → {v // cp v=i} := fun e => ⟨src e.1,e.2⟩

def compDst {P S E I : Type*} (src : E → P) (dst : E → S)
    (cp : P → I) (cs : S → I) (h : ∀ e,cp (src e)=cs (dst e)) (i : I) :
    {e // cp (src e)=i} → {v // cs v=i} := fun e => ⟨dst e.1,(h e.1).symm.trans e.2⟩

theorem comp_fiber_src {P E I G : Type*} [Fintype E] [DecidableEq P] [DecidableEq I]
    [AddCommMonoid G] (src : E → P) (cp : P → I) (i : I)
    (v : {v // cp v=i}) (w : E → G) :
    (∑ e ∈ Finset.univ.filter (fun e => compSrc src cp i e=v),w e.1)=
      ∑ e ∈ Finset.univ.filter (fun e => src e=v.1),w e := by
  classical
  rw [Finset.sum_filter,Finset.sum_filter]
  have heq (e : {e // cp (src e)=i}) : compSrc src cp i e=v ↔ src e.1=v.1 :=
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  simp_rw [heq]
  exact restricted_fiber_sum src v.1 (fun e => cp (src e)=i) w
    (fun e he => by rw [he]; exact v.2)

theorem comp_fiber_dst {P S E I G : Type*} [Fintype E] [DecidableEq S] [DecidableEq I]
    [AddCommMonoid G] (src : E → P) (dst : E → S) (cp : P → I) (cs : S → I)
    (h : ∀ e,cp (src e)=cs (dst e)) (i : I)
    (v : {v // cs v=i}) (w : E → G) :
    (∑ e ∈ Finset.univ.filter (fun e => compDst src dst cp cs h i e=v),w e.1)=
      ∑ e ∈ Finset.univ.filter (fun e => dst e=v.1),w e := by
  classical
  rw [Finset.sum_filter,Finset.sum_filter]
  have heq (e : {e // cp (src e)=i}) : compDst src dst cp cs h i e=v ↔ dst e.1=v.1 :=
    ⟨fun h' => congrArg Subtype.val h',fun h' => Subtype.ext h'⟩
  simp_rw [heq]
  exact restricted_fiber_sum dst v.1 (fun e => cp (src e)=i) w
    (fun e he => by rw [h e,he]; exact v.2)

/-- Counts on one actual component of the true-corner graph. All
parallel corner occurrences count in the fibers and in beta. -/
theorem component_incidence {P S E I : Type*}
    [Fintype P] [Fintype S] [Fintype E] [DecidableEq P] [DecidableEq S] [DecidableEq I]
    (n : ℕ) (src : E → P) (dst : E → S) (cp : P → I) (cs : S → I)
    (same : ∀ e,cp (src e)=cs (dst e))
    (w : E → ℝ)
    (p t bp fp : P → ℕ) (q s bs fs : S → ℕ)
    (haP : ∀ v,(∑ e ∈ Finset.univ.filter (fun e => src e=v),w e) =
      (n:ℝ)*(2*p v)+4*t v)
    (haS : ∀ v,(∑ e ∈ Finset.univ.filter (fun e => dst e=v),w e) =
      (n:ℝ)*(2*q v)+(n:ℝ)*s v)
    (hdP : ∀ v,(Finset.univ.filter fun e => src e=v).card+t v+bp v+fp v=p v+2)
    (hdS : ∀ v,(Finset.univ.filter fun e => dst e=v).card+s v+bs v+fs v=q v+2)
    (hnP : ∀ v,t v=0 → 2 ≤ (Finset.univ.filter fun e => src e=v).card)
    (hnS : ∀ v,s v=0 → 2 ≤ (Finset.univ.filter fun e => dst e=v).card)
    (i : I)
    (hconn : (cornerGraph (compSrc src cp i) (compDst src dst cp cs same i)).Connected) :
    let beta := Fintype.card {e // cp (src e)=i}+1-
      (Fintype.card {v // cp v=i}+Fintype.card {v // cs v=i})
    (4*componentSum cp t i+n*(2*componentSum cp p i)=
      n*(2*componentSum cs q i+componentSum cs s i)) ∧
    (2*beta+componentSum cp t i+componentSum cs s i+
      componentSum cp bp i+componentSum cs bs i+componentSum cp fp i+componentSum cs fs i=
      componentSum cp p i+componentSum cs q i+2) ∧
    1 ≤ componentSum cp t i+componentSum cs s i+beta := by
  classical
  let P' := {v // cp v=i}
  let S' := {v // cs v=i}
  let E' := {e // cp (src e)=i}
  let a : E' → P' := compSrc src cp i
  let b : E' → S' := compDst src dst cp cs same i
  have hP (v : P') : (∑ e ∈ Finset.univ.filter (fun e => a e=v),w e.1)=
      (n:ℝ)*(2*p v.1)+4*t v.1 := (comp_fiber_src src cp i v w).trans (haP v.1)
  have hS (v : S') : (∑ e ∈ Finset.univ.filter (fun e => b e=v),w e.1)=
      (n:ℝ)*(2*q v.1)+(n:ℝ)*s v.1 := (comp_fiber_dst src dst cp cs same i v w).trans (haS v.1)
  have hcP (v : P') : (Finset.univ.filter fun e => a e=v).card =
      (Finset.univ.filter fun e => src e=v.1).card := by
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one] using
      (comp_fiber_src src cp i v (fun _ => (1:ℕ)))
  have hcS (v : S') : (Finset.univ.filter fun e => b e=v).card =
      (Finset.univ.filter fun e => dst e=v.1).card := by
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one] using
      (comp_fiber_dst src dst cp cs same i v (fun _ => (1:ℕ)))
  have hdegP (v : P') : (Finset.univ.filter fun e => a e=v).card+t v.1+bp v.1+fp v.1=p v.1+2 := by
    rw [hcP]
    exact hdP v.1
  have hdegS (v : S') : (Finset.univ.filter fun e => b e=v).card+s v.1+bs v.1+fs v.1=q v.1+2 := by
    rw [hcS]
    exact hdS v.1
  have hangle := incidence_angle_balance a b (fun e => w e.1) n
    (fun v => p v.1) (fun v => t v.1) (fun v => q v.1) (fun v => s v.1) hP hS
  have heuler := incidence_cycle_identity a b
    (fun v => p v.1) (fun v => t v.1) (fun v => bp v.1) (fun v => fp v.1)
    (fun v => q v.1) (fun v => s v.1) (fun v => bs v.1) (fun v => fs v.1)
    hdegP hdegS hconn
  dsimp
  simp only [componentSum_subtype]
  refine ⟨hangle,heuler,?_⟩
  by_contra hn
  have hP0 (v : P') : t v.1=0 := by
    have hv : t v.1 ≤ ∑ a : P',t a.1 :=
      Finset.single_le_sum (f := fun a : P' => t a.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    omega
  have hS0 (v : S') : s v.1=0 := by
    have hv : s v.1 ≤ ∑ a : S',s a.1 :=
      Finset.single_le_sum (f := fun a : S' => s a.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    omega
  have hb := corner_free_cycle a b (fun v => by rw [hcP]; exact hnP v.1 (hP0 v))
    (fun v => by rw [hcS]; exact hnS v.1 (hS0 v))
  omega

/-- The local wedge table receives the handshake from the actual
cut incidence, rather than an independent cardinality assumption. -/
noncomputable def placementFromCut {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (n k : ℕ) (hn : 3 ≤ n) (tail head : E → V) (W : V → WedgeInput n)
    (hdeg : ∀ v,(W v).degree=incidenceDegree tail head v)
    (hTarget : (∑ v,(W v).target)=n)
    (hEuler : Fintype.card E+1=Fintype.card V+k)
    (hRoots : 2 ≤ (∑ v,(W v).root)+(∑ v,(W v).split)) :
    PlacementTable V n k :=
  placementOfWedges n k hn W (Fintype.card E) hTarget hEuler
    (by simp only [hdeg]; exact incidence_handshake tail head) hRoots

/-- Final consumer of the two physical tables and the actual finite
true-vertex partition. Only geometry and intrinsic incidence data
are premises; all global component equations and the lower bound
are derived using the existing verified theorems. -/
theorem lower_bound_from_true_vd {P S E I : Type*}
    [Fintype P] [Fintype S] [Fintype E] [Fintype I] [DecidableEq P] [DecidableEq S] [DecidableEq I]
    (n k : ℕ) (hn : 5 ≤ n) (T : PlacementTable P n k) (U : PlacementTable S 4 k)
    (kp : P → Prop) [DecidablePred kp] (ks : S → Prop) [DecidablePred ks]
    (cp : {v // kp v} → I) (cs : {v // ks v} → I) (defaultLabel : I)
    (src : E → {v // kp v}) (dst : E → {v // ks v})
    (same : ∀ e,cp (src e)=cs (dst e)) (w : E → ℝ)
    (hzP : ∀ v,¬kp v → T.target v=0 ∧ T.resource v=0 ∧ T.root v=0 ∧ T.flat v=0)
    (hzS : ∀ v,¬ks v → U.target v=0 ∧ U.resource v=0 ∧ U.root v=0 ∧ U.flat v=0)
    (haP : ∀ v : {v // kp v}, (∑ e ∈ Finset.univ.filter (fun e => src e=v),w e)=
      (n:ℝ)*(2*T.resource v.1)+4*T.target v.1)
    (haS : ∀ v : {v // ks v}, (∑ e ∈ Finset.univ.filter (fun e => dst e=v),w e)=
      (n:ℝ)*(2*U.resource v.1)+(n:ℝ)*U.target v.1)
    (hdP : ∀ v : {v // kp v}, (Finset.univ.filter fun e => src e=v).card+
      T.target v.1+T.root v.1+T.flat v.1=T.resource v.1+2)
    (hdS : ∀ v : {v // ks v}, (Finset.univ.filter fun e => dst e=v).card+
      U.target v.1+U.root v.1+U.flat v.1=U.resource v.1+2)
    (hnP : ∀ v : {v // kp v},T.target v.1=0 → 2 ≤ (Finset.univ.filter fun e => src e=v).card)
    (hnS : ∀ v : {v // ks v},U.target v.1=0 → 2 ≤ (Finset.univ.filter fun e => dst e=v).card)
    (hconn : ∀ i,(cornerGraph (compSrc src cp i) (compDst src dst cp cs same i)).Connected)
    (hcv : (∑ v,T.cv v)=∑ v,U.cv v)
    (hrf : (∑ v,T.rf v)=∑ v,U.rf v)
    (harc : 4+(∑ v,U.split v) ≤ 2*((∑ v,U.root v)+(∑ v,U.split v))) :
    1+(n+3)/4 ≤ k ∧ (n%4=3 → 2+(n+3)/4 ≤ k) := by
  classical
  let pc := extendComponent kp cp defaultLabel
  let sc := extendComponent ks cs defaultLabel
  let beta (i : I) := Fintype.card {e // cp (src e)=i}+1-
    (Fintype.card {v // cp v=i}+Fintype.card {v // cs v=i})
  have hp (f : P → ℕ) (hf : ∀ v,¬kp v → f v=0) (i : I) :
      componentSum pc f i=componentSum cp (fun v => f v.1) i :=
    componentSum_extend kp cp defaultLabel f hf i
  have hs (f : S → ℕ) (hf : ∀ v,¬ks v → f v=0) (i : I) :
      componentSum sc f i=componentSum cs (fun v => f v.1) i :=
    componentSum_extend ks cs defaultLabel f hf i
  have ht (i : I) := hp T.target (fun v h => (hzP v h).1) i
  have hr (i : I) := hp T.resource (fun v h => (hzP v h).2.1) i
  have hb (i : I) := hp T.root (fun v h => (hzP v h).2.2.1) i
  have hf (i : I) := hp T.flat (fun v h => (hzP v h).2.2.2) i
  have ht' (i : I) := hs U.target (fun v h => (hzS v h).1) i
  have hr' (i : I) := hs U.resource (fun v h => (hzS v h).2.1) i
  have hb' (i : I) := hs U.root (fun v h => (hzS v h).2.2.1) i
  have hf' (i : I) := hs U.flat (fun v h => (hzS v h).2.2.2) i
  have hc (i : I) := component_incidence n src dst cp cs same w
    (fun v => T.resource v.1) (fun v => T.target v.1) (fun v => T.root v.1) (fun v => T.flat v.1)
    (fun v => U.resource v.1) (fun v => U.target v.1) (fun v => U.root v.1) (fun v => U.flat v.1)
    haP haS hdP hdS hnP hnS i (hconn i)
  apply unified_resource_bound n k (resourceDataOfTables n k T U pc sc beta hcv hrf ?_ ?_ ?_ harc) hn
  · intro i
    rw [ht,hr,ht',hr']
    exact (hc i).1
  · intro i
    rw [ht,hr,hb,hf,ht',hr',hb',hf']
    exact (hc i).2.1
  · intro i
    rw [ht,ht']
    exact (hc i).2.2

#print axioms sum_restrict_zero
#print axioms componentSum_subtype
#print axioms restricted_fiber_sum
#print axioms comp_fiber_src
#print axioms comp_fiber_dst
#print axioms component_incidence
#print axioms placementFromCut
#print axioms lower_bound_from_true_vd
end DudeneyReflections.E.Round11
