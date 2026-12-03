import Mathlib

/-! Round 7: independent arithmetic of the A24 resource interface.
No claim that these hypotheses have yet been extracted in Lean from
the upstream polygonal disk definition. -/
namespace DudeneyReflections.E.Round7
open scoped BigOperators

/-- Convex-minus-reflex count and the two-root resource bound. -/
theorem resource_basic (n k bp cp fp bs cs fs is : ℕ)
    (hcc : n+bp+2*cp+fp = 4+bs+2*cs+fs)
    (hB : bs+is ≤ 2*(k-1)) (hI : is+2 ≤ 2*(k-1))
    (hCF : cs+fs ≤ is) : n+2 ≤ 4*k := by omega

/-- Equality for n=4k-2 forces two open-side S roots, no P
noncorner roots, and no flat sectors in either placement. -/
theorem even_saturation (n k bp cp fp bs cs fs is : ℕ)
    (hn : n+2=4*k)
    (hcc : n+bp+2*cp+fp = 4+bs+2*cs+fs)
    (hB : bs+is ≤ 2*(k-1)) (hI : is+2 ≤ 2*(k-1))
    (hCF : cs+fs ≤ is) :
    bp=0 ∧ cp=0 ∧ fp=0 ∧ bs=2 ∧ fs=0 := by omega

/-- Sum of the component corner units a,b and cycle rank beta is
exactly the number of components at even saturation. Each component
consumes at least one unit, so it consumes exactly one. -/
theorem saturated_component_weights {I : Type*} [Fintype I]
    (j : ℕ) (a b p q B beta : I → ℕ)
    (ha : ∑ i, a i = 2) (hb : ∑ i, b i = 2)
    (hp : ∑ i, p i = 2*j) (hq : ∑ i, q i = 2*j)
    (hB : ∑ i, B i = 2)
    (he : ∀ i, 2*beta i+(2*j+1)*a i+2*b i+B i=p i+q i+2)
    (hn : ∀ i, 1 ≤ a i+b i+beta i) :
    ∀ i, a i+b i+beta i=1 := by
  classical
  have hs : (∑ i, (2*beta i+(2*j+1)*a i+2*b i+B i)) =
      ∑ i, (p i+q i+2) := Finset.sum_congr rfl (fun i _ => he i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Nat.nsmul_eq_mul] at hs
  rw [ha,hb,hp,hq,hB] at hs
  have hw : (∑ i, (a i+b i+beta i)) = Fintype.card I := by
    simp only [Finset.sum_add_distrib,ha,hb]
    omega
  intro i
  by_contra hne
  have hlt : (∑ _l : I, (1 : ℕ)) < ∑ l, (a l+b l+beta l) :=
    Finset.sum_lt_sum (fun l _ => hn l) ⟨i,Finset.mem_univ i,by have h := hn i; omega⟩
  rw [hw] at hlt
  simp at hlt

/-- A square-only tree with two square corners cannot occur if all
noncorner roots are in S: B≤q contradicts both component equations.
This avoids the separate resource-minimum comparison of the scouting proof. -/
theorem square_only_tree_impossible (p q B : ℕ)
    (hbalance : q+1=p) (hEuler : 2+B=p+q+2)
    (hB : B≤q) : False := by omega

theorem even_saturated_components_impossible {I : Type*} [Fintype I]
    (j : ℕ) (a b p q B beta : I → ℕ)
    (ha : ∑ i, a i = 2) (hb : ∑ i, b i = 2)
    (hp : ∑ i, p i = 2*j) (hq : ∑ i, q i = 2*j)
    (hB : ∑ i, B i = 2)
    (he : ∀ i, 2*beta i+(2*j+1)*a i+2*b i+B i=p i+q i+2)
    (hn : ∀ i, 1 ≤ a i+b i+beta i)
    (hbal : ∀ i, q i+b i=p i+a i)
    (hroot : ∀ i, B i≤q i) : False := by
  have hw := saturated_component_weights j a b p q B beta ha hb hp hq hB he hn
  have hz : ∀ i, b i=0 := by
    intro i
    by_contra hne
    have hi := hw i
    have hb1 : b i=1 := by omega
    have ha0 : a i=0 := by omega
    have hbeta : beta i=0 := by omega
    have h1 := hbal i
    have h2 := he i
    rw [ha0,hb1] at h1 h2
    rw [hbeta] at h2
    exact square_only_tree_impossible (p i) (q i) (B i) (by omega) (by omega) (hroot i)
  simp [hz] at hb

/-- Odd polygon: b=s/2; all n source corners lie in Y. -/
theorem odd_component_bound (n k p q b B F beta : ℕ)
    (hp : p≤2*(k-1)) (hq : q≤2*(k-1))
    (hbal : p+2=q+b)
    (he : 2*beta+n+2*b+B+F=p+q+2) :
    n≤4*(k-1) := by omega

/-- Odd n=4j+3, k=j+2 cannot saturate the bound:
if all S resource is in Y, zero S corners requires B≥2, and
two S corners requires B≥1 by the square arc packing. -/
theorem odd_saturation_impossible (j p q b B F beta : ℕ)
    (hp : p≤2*j+2) (hq : q≤2*j+2) (hb : b≤2)
    (hbal : p+2=q+b)
    (he : 2*beta+(4*j+3)+2*b+B+F=p+q+2)
    (h0 : q=2*j+2 → b=0 → 2≤B)
    (h1 : q=2*j+2 → b=1 → 1≤B) : False := by
  have hcase : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hcase with h | h | h
  · have hq' : q=2*j+2 := by omega
    have hB := h0 hq' h
    omega
  · have hq' : q=2*j+2 := by omega
    have hB := h1 hq' h
    omega
  · omega

theorem square_arc_no_two_split (J c : ℕ) (h : 4+c≤2*J)
    (_hJ : 2≤J) (hc : J=c) (hb : c≤2) : False := by omega

/-- Rounding of the basic bound, with the unique even equality
case excluded by the saturated component theorem. -/
theorem even_rounding (n k : ℕ) (hn : n%2=0)
    (h : n+2≤4*k) (hex : n+2≠4*k) : n≤4*(k-1) := by omega

theorem odd_rounding_strong (n k : ℕ) (hn : n%4=3)
    (h : n≤4*(k-1)) (hex : n+5≠4*k) : n≤4*(k-2) := by omega

/-- Generic Nat-infimum rounding: the nonempty feasible set is explicit.
Use r=1 for all n≥5 and r=2 for n≡3 mod 4. -/
theorem resource_minimum_bound (S : Set ℕ) (n r : ℕ) (hn : 0 < n)
    (hne : S.Nonempty) (h : ∀ k ∈ S, n≤4*(k-r)) :
    r + (n + 3) / 4 ≤ sInf S := by
  apply le_csInf hne
  intro k hk
  have hk' := h k hk
  omega


/-! Round 8: a single finite resource interface, with no special-case
saturation assumptions. Geometry must supply these fields. -/
structure ResourceData (I : Type*) [Fintype I] (n k : ℕ) where
  t : I → ℕ
  s : I → ℕ
  p : I → ℕ
  q : I → ℕ
  bp : I → ℕ
  bs : I → ℕ
  fp : I → ℕ
  fs : I → ℕ
  c : I → ℕ
  beta : I → ℕ
  cp : ℕ
  cs : ℕ
  excessS : ℕ
  totalT : ∑ i, t i = n
  totalS : ∑ i, s i = 4
  totalP : ∑ i, p i = 2*(k-1)
  totalQ : ∑ i, q i = 2*(k-1)
  angle : ∀ i, 4*t i+n*(2*p i)=n*(2*q i+s i)
  euler : ∀ i, 2*beta i+t i+s i+bp i+bs i+fp i+fs i=p i+q i+2
  nonemptyWeight : ∀ i, 1 ≤ t i+s i+beta i
  rootCost : ∀ i, bs i+c i ≤ q i
  splitCost : ∀ i, c i ≤ s i
  twoRoots : 2 ≤ (∑ i, bs i)+(∑ i, c i)
  arcPacking : 4+(∑ i, c i) ≤ 2*((∑ i, bs i)+(∑ i, c i))
  cornerCount : n+(∑ i, bp i)+2*cp+(∑ i, fp i) =
    4+(∑ i, bs i)+2*cs+(∑ i, fs i)
  boundaryBudget : (∑ i, bs i)+excessS ≤ 2*(k-1)
  interiorBudget : excessS+2 ≤ 2*(k-1)
  flatBudget : cs+(∑ i, fs i) ≤ excessS

theorem entry_le_total {I : Type*} [Fintype I] (f : I → ℕ) (i : I) :
    f i ≤ ∑ j, f j := by
  classical
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem entry_zero_off_saturation {I : Type*} [Fintype I] (f : I → ℕ)
    (i j : I) (hne : j ≠ i) (h : f i = ∑ l, f l) : f j=0 := by
  classical
  have hs := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ i)
  have hj : f j ≤ ∑ l ∈ Finset.univ.erase i, f l :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ j⟩)
  omega

/-- The actual scaled angle balance implies the needed divisibility,
rather than requiring a second independent charge hypothesis. -/
theorem angle_divisibility (n t s p q : ℕ)
    (h : 4*t+n*(2*p)=n*(2*q+s)) : n ∣ 4*t := by
  have h' : n ∣ 4*t+n*(2*p) := ⟨2*q+s,h⟩
  exact (Nat.dvd_add_iff_left (dvd_mul_right n (2*p))).mpr h'

theorem odd_angle_data (n t s p q : ℕ) (hn : 0 < n)
    (hodd : Odd n) (ht : t≤n) (h : 4*t+n*(2*p)=n*(2*q+s)) :
    (t=0 ∨ t=n) ∧ ∃ b : ℕ, s=2*b ∧ (t=n → p+2=q+b) := by
  have hc : Nat.Coprime n 4 := by
    have hc2 : Nat.Coprime n 2 := Nat.coprime_two_right.mpr hodd
    have hc4 := (Nat.coprime_pow_right_iff (by decide : 0 < 2) n 2).mpr hc2
    simpa using hc4
  have hd : n ∣ t := hc.dvd_of_dvd_mul_left (angle_divisibility n t s p q h)
  have ht' : t=0 ∨ t=n := by
    by_cases hz : t=0
    · exact Or.inl hz
    · exact Or.inr (le_antisymm ht (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd))
  refine ⟨ht',?_⟩
  rcases ht' with hz | hz
  · have he : n*(2*p)=n*(2*q+s) := by simpa [hz] using h
    have he' := Nat.eq_of_mul_eq_mul_left hn he
    refine ⟨s/2,by omega,?_⟩
    omega
  · have he : n*(4+2*p)=n*(2*q+s) := by
      calc
        n*(4+2*p) = 4*t+n*(2*p) := by rw [hz]; ring
        _ = _ := h
    have he' := Nat.eq_of_mul_eq_mul_left hn he
    exact ⟨s/2,by omega,by omega⟩

theorem even_angle_data (m t s p q : ℕ) (hm : 0 < m) (hodd : Odd m)
    (h : 4*t+(2*m)*(2*p)=(2*m)*(2*q+s)) :
    ∃ a b : ℕ, t=m*a ∧ s=2*b ∧ q+b=p+a := by
  have he : 2*(2*t+m*(2*p))=2*(m*(2*q+s)) := by
    calc
      2*(2*t+m*(2*p)) = 4*t+(2*m)*(2*p) := by ring
      _ = (2*m)*(2*q+s) := h
      _ = 2*(m*(2*q+s)) := by ring
  have he' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he
  have hd' : m ∣ 2*t+m*(2*p) := ⟨2*q+s,he'⟩
  have hd : m ∣ 2*t := (Nat.dvd_add_iff_left (dvd_mul_right m (2*p))).mpr hd'
  have ht : m ∣ t := (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hd
  obtain ⟨a,ha⟩ := ht
  have hmul : m*(2*a+2*p)=m*(2*q+s) := by
    calc
      m*(2*a+2*p)=2*t+m*(2*p) := by rw [ha]; ring
      _ = _ := he'
  have hcancel := Nat.eq_of_mul_eq_mul_left hm hmul
  exact ⟨a,s/2,ha,by omega,by omega⟩

theorem unified_even_exclusion {I : Type*} [Fintype I] (n k : ℕ)
    (D : ResourceData I n k) (_hn : n%4=2) (heq : n+2=4*k) : False := by
  classical
  let j := k-1
  have hn' : n=2*(2*j+1) := by dsimp [j]; omega
  have hm : 0 < 2*j+1 := by omega
  have hod : Odd (2*j+1) := ⟨j,by omega⟩
  have hsat := even_saturation n k _ D.cp _ _ D.cs _ D.excessS heq
    D.cornerCount D.boundaryBudget D.interiorBudget D.flatBudget
  rcases hsat with ⟨hbp,_,hfp,hbs,hfs⟩
  have hp0 : ∀ i, D.bp i=0 := fun i => by have h := entry_le_total D.bp i; omega
  have hf0 : ∀ i, D.fp i=0 := fun i => by have h := entry_le_total D.fp i; omega
  have hg0 : ∀ i, D.fs i=0 := fun i => by have h := entry_le_total D.fs i; omega
  have hex : ∀ i, ∃ a b : ℕ, D.t i=(2*j+1)*a ∧ D.s i=2*b ∧ D.q i+b=D.p i+a := by
    intro i
    apply even_angle_data (2*j+1) _ _ _ _ hm hod
    simpa only [← hn'] using D.angle i
  choose a b ht hs hb using hex
  have ha' := D.totalT
  simp_rw [ht, ← Finset.mul_sum] at ha'
  have ha : ∑ i, a i=2 := Nat.eq_of_mul_eq_mul_left hm (by rw [ha',hn']; ring)
  have hb' := D.totalS
  simp_rw [hs, ← Finset.mul_sum] at hb'
  have hbsum : ∑ i, b i=2 := by omega
  have he : ∀ i, 2*D.beta i+(2*j+1)*a i+2*b i+D.bs i=D.p i+D.q i+2 := by
    intro i
    have h := D.euler i
    rw [ht i, hs i, hp0 i, hf0 i, hg0 i] at h
    omega
  have hw : ∀ i, 1≤a i+b i+D.beta i := by
    intro i
    by_contra! hc
    have h := D.nonemptyWeight i
    have ha0 : a i=0 := by omega
    have hb0 : b i=0 := by omega
    rw [ht i,hs i,ha0,hb0] at h
    simp at h
    omega
  exact even_saturated_components_impossible j a b D.p D.q D.bs D.beta ha hbsum
    D.totalP D.totalQ hbs he hw hb (fun i => by have h := D.rootCost i; omega)

/-- All source corners in one component, with actual root counts
rather than hand-supplied saturation implications. -/
theorem unified_odd_bounds {I : Type*} [Fintype I] (n k : ℕ)
    (D : ResourceData I n k) (hn : 5≤n) (hodd : Odd n) :
    n≤4*(k-1) ∧ (n%4=3 → n≤4*(k-2)) := by
  classical
  have hpos : 0 < n := by omega
  have hex : ∃ i, 0 < D.t i := by
    by_contra! h
    have hz : ∀ i, D.t i=0 := fun i => by have hi := h i; omega
    have ht := D.totalT
    simp [hz] at ht
    omega
  obtain ⟨i,hi⟩ := hex
  have htbound : D.t i≤n := (entry_le_total D.t i).trans_eq D.totalT
  obtain ⟨ht',b,hs,hbal'⟩ := odd_angle_data n (D.t i) (D.s i) (D.p i) (D.q i)
    hpos hodd htbound (D.angle i)
  have ht : D.t i=n := by omega
  have hbal := hbal' ht
  have hp : D.p i≤2*(k-1) := (entry_le_total D.p i).trans_eq D.totalP
  have hq : D.q i≤2*(k-1) := (entry_le_total D.q i).trans_eq D.totalQ
  have hsi : D.s i≤4 := (entry_le_total D.s i).trans_eq D.totalS
  have hb : b≤2 := by omega
  have he := D.euler i
  rw [ht,hs] at he
  have hbase : n≤4*(k-1) := by omega
  refine ⟨hbase,?_⟩
  intro hmod
  apply odd_rounding_strong n k hmod hbase
  intro heq
  have hqeq : D.q i=2*(k-1) := by omega
  have hsat : D.q i=∑ l, D.q l := by rw [D.totalQ]; exact hqeq
  have hz : ∀ l, l≠i → D.q l=0 := fun l hl => entry_zero_off_saturation D.q i l hl hsat
  have hbs0 : ∀ l, l≠i → D.bs l=0 := fun l hl => by
    have h := D.rootCost l
    rw [hz l hl] at h
    omega
  have hc0 : ∀ l, l≠i → D.c l=0 := fun l hl => by
    have h := D.rootCost l
    rw [hz l hl] at h
    omega
  have hbsum : (∑ l, D.bs l)=D.bs i := Finset.sum_eq_single i
    (fun l _ hl => hbs0 l hl) (by simp)
  have hcsum : (∑ l, D.c l)=D.c i := Finset.sum_eq_single i
    (fun l _ hl => hc0 l hl) (by simp)
  have hr := D.twoRoots
  have ha := D.arcPacking
  rw [hbsum,hcsum] at hr ha
  have hc := D.splitCost i
  omega

theorem unified_resource_bound {I : Type*} [Fintype I] (n k : ℕ)
    (D : ResourceData I n k) (hn : 5≤n) :
    1+(n+3)/4 ≤ k ∧ (n%4=3 → 2+(n+3)/4 ≤ k) := by
  by_cases hodd : n%2=1
  · have ho : Odd n := ⟨n/2,by omega⟩
    have h := unified_odd_bounds n k D hn ho
    exact ⟨by omega,fun hm => by have hh := h.2 hm; omega⟩
  · have hbasic := resource_basic n k _ D.cp _ _ D.cs _ D.excessS
      D.cornerCount D.boundaryBudget D.interiorBudget D.flatBudget
    have hne : n+2≠4*k := by
      intro he
      exact unified_even_exclusion n k D (by omega) he
    have h := even_rounding n k (by omega) hbasic hne
    exact ⟨by omega,by omega⟩


/-- Once the finite actual resource data are extracted, this is exactly
the three-piece frontier for every regular n≥5. -/
theorem three_piece_frontier {I : Type*} [Fintype I] (n : ℕ)
    (D : ResourceData I n 3) (hn : 5≤n) : n=5 ∨ n=6 ∨ n=8 := by
  have h := unified_resource_bound n 3 D hn
  by_cases he : n=7
  · have hh := h.2 (by omega)
    omega
  · omega

/-- Conditional minimum theorem, with nonemptiness and extraction
explicit. Fin m represents the finite component index type. -/
theorem unified_minimum_bound (S : Set ℕ) (n : ℕ) (hn : 5≤n)
    (hne : S.Nonempty)
    (extract : ∀ k ∈ S, ∃ m : ℕ, Nonempty (ResourceData (Fin m) n k)) :
    1+(n+3)/4 ≤ sInf S ∧ (n%4=3 → 2+(n+3)/4 ≤ sInf S) := by
  constructor
  · apply le_csInf hne
    intro k hk
    obtain ⟨m,⟨D⟩⟩ := extract k hk
    exact (unified_resource_bound n k D hn).1
  · intro hm
    apply le_csInf hne
    intro k hk
    obtain ⟨m,⟨D⟩⟩ := extract k hk
    exact (unified_resource_bound n k D hn).2 hm


/-! Round 9: aggregate actual vertex count tables into ResourceData.
The physical cut mesh supplies the vertex-local equations, rather than
supplying global resource and convex/reflex constraints separately. -/
structure PlacementTable (V : Type*) [Fintype V] (n k : ℕ) where
  target : V → ℕ
  resource : V → ℕ
  inward : V → ℕ
  excess : V → ℕ
  root : V → ℕ
  split : V → ℕ
  flat : V → ℕ
  convexJunction : V → ℕ
  cv : V → ℕ
  rf : V → ℕ
  edges : ℕ
  totalTarget : ∑ v,target v = n
  meshEuler : edges+1 = Fintype.card V+k
  meshHandshake : (∑ v, (resource v+2))=2*edges
  resourceSplit : ∀ v, resource v = inward v+excess v
  rootBudget : ∀ v, root v+split v ≤ inward v
  splitBudget : ∀ v, split v ≤ target v
  flatBudget : ∀ v, convexJunction v+flat v ≤ excess v
  localCC : ∀ v, cv v = rf v+target v+resource v+root v+2*convexJunction v+flat v
  twoRoots : 2 ≤ (∑ v,root v)+(∑ v,split v)

theorem placement_total_resource {V : Type*} [Fintype V] (n k : ℕ)
    (T : PlacementTable V n k) : (∑ v,T.resource v)=2*(k-1) := by
  have h := T.meshHandshake
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at h
  have he := T.meshEuler
  omega

theorem placement_budgets {V : Type*} [Fintype V] (n k : ℕ)
    (T : PlacementTable V n k) :
    (∑ v,T.root v)+(∑ v,T.excess v) ≤ 2*(k-1) ∧
    (∑ v,T.excess v)+2 ≤ 2*(k-1) ∧
    (∑ v,T.convexJunction v)+(∑ v,T.flat v) ≤ ∑ v,T.excess v := by
  have hR := placement_total_resource n k T
  have hsplit : (∑ v,T.resource v)=∑ v,(T.inward v+T.excess v) :=
    Finset.sum_congr rfl (fun v _ => T.resourceSplit v)
  have hr : (∑ v,(T.root v+T.split v)) ≤ ∑ v,T.inward v :=
    Finset.sum_le_sum (fun v _ => T.rootBudget v)
  have hf : (∑ v,(T.convexJunction v+T.flat v)) ≤ ∑ v,T.excess v :=
    Finset.sum_le_sum (fun v _ => T.flatBudget v)
  simp only [Finset.sum_add_distrib] at hsplit hr hf
  have ht := T.twoRoots
  omega

theorem placement_cc_total {V : Type*} [Fintype V] (n k : ℕ)
    (T : PlacementTable V n k) :
    (∑ v,T.cv v)=(∑ v,T.rf v)+n+2*(k-1)+(∑ v,T.root v)+
      2*(∑ v,T.convexJunction v)+(∑ v,T.flat v) := by
  have h : (∑ v,T.cv v)=∑ v,(T.rf v+T.target v+T.resource v+T.root v+
      2*T.convexJunction v+T.flat v) :=
    Finset.sum_congr rfl (fun v _ => T.localCC v)
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,T.totalTarget,
    placement_total_resource n k T] using h

def componentSum {V I : Type*} [Fintype V] [DecidableEq I]
    (comp : V → I) (f : V → ℕ) (i : I) : ℕ :=
  ∑ v ∈ Finset.univ with comp v = i, f v

theorem componentSum_total {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]
    (comp : V → I) (f : V → ℕ) :
    (∑ i, componentSum comp f i)=∑ v,f v :=
  Finset.sum_fiberwise Finset.univ comp f

theorem componentSum_root_cost {V I : Type*} [Fintype V] [DecidableEq I]
    (comp : V → I) (n k : ℕ) (T : PlacementTable V n k) (i : I) :
    componentSum comp T.root i+componentSum comp T.split i ≤ componentSum comp T.resource i := by
  unfold componentSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  have h := T.rootBudget v
  have hr := T.resourceSplit v
  omega

theorem componentSum_split_cost {V I : Type*} [Fintype V] [DecidableEq I]
    (comp : V → I) (n k : ℕ) (T : PlacementTable V n k) (i : I) :
    componentSum comp T.split i ≤ componentSum comp T.target i := by
  exact Finset.sum_le_sum (fun v _ => T.splitBudget v)

/-- Constructor from vertex-local mesh counts and actual VD components.
The component angle and Euler premises are exactly the output of the
checked GeometryIncidence incidence_angle_balance/incidence_cycle_identity
lemmas. The global resource/CC/budget fields are derived here. -/
def resourceDataOfTables {P S I : Type*} [Fintype P] [Fintype S] [Fintype I] [DecidableEq I]
    (n k : ℕ) (T : PlacementTable P n k) (U : PlacementTable S 4 k)
    (cp : P → I) (cs : S → I) (beta : I → ℕ)
    (hcv : (∑ v,T.cv v)=∑ v,U.cv v)
    (hrf : (∑ v,T.rf v)=∑ v,U.rf v)
    (hangle : ∀ i, 4*componentSum cp T.target i+n*(2*componentSum cp T.resource i)=
      n*(2*componentSum cs U.resource i+componentSum cs U.target i))
    (heuler : ∀ i, 2*beta i+componentSum cp T.target i+componentSum cs U.target i+
      componentSum cp T.root i+componentSum cs U.root i+
      componentSum cp T.flat i+componentSum cs U.flat i=
      componentSum cp T.resource i+componentSum cs U.resource i+2)
    (hweight : ∀ i, 1 ≤ componentSum cp T.target i+componentSum cs U.target i+beta i)
    (harc : 4+(∑ v,U.split v) ≤ 2*((∑ v,U.root v)+(∑ v,U.split v))) :
    ResourceData I n k where
  t := componentSum cp T.target
  s := componentSum cs U.target
  p := componentSum cp T.resource
  q := componentSum cs U.resource
  bp := componentSum cp T.root
  bs := componentSum cs U.root
  fp := componentSum cp T.flat
  fs := componentSum cs U.flat
  c := componentSum cs U.split
  beta := beta
  cp := ∑ v,T.convexJunction v
  cs := ∑ v,U.convexJunction v
  excessS := ∑ v,U.excess v
  totalT := (componentSum_total cp T.target).trans T.totalTarget
  totalS := (componentSum_total cs U.target).trans U.totalTarget
  totalP := (componentSum_total cp T.resource).trans (placement_total_resource n k T)
  totalQ := (componentSum_total cs U.resource).trans (placement_total_resource 4 k U)
  angle := hangle
  euler := heuler
  nonemptyWeight := hweight
  rootCost := componentSum_root_cost cs 4 k U
  splitCost := componentSum_split_cost cs 4 k U
  twoRoots := by rw [componentSum_total,componentSum_total]; exact U.twoRoots
  arcPacking := by simp only [componentSum_total]; exact harc
  cornerCount := by
    simp only [componentSum_total]
    have hp := placement_cc_total n k T
    have hs := placement_cc_total 4 k U
    omega
  boundaryBudget := by rw [componentSum_total]; exact (placement_budgets 4 k U).1
  interiorBudget := (placement_budgets 4 k U).2.1
  flatBudget := by rw [componentSum_total]; exact (placement_budgets 4 k U).2.2


#print axioms resource_basic
#print axioms even_saturation
#print axioms saturated_component_weights
#print axioms square_only_tree_impossible
#print axioms even_saturated_components_impossible
#print axioms odd_component_bound
#print axioms odd_saturation_impossible
#print axioms square_arc_no_two_split
#print axioms even_rounding
#print axioms odd_rounding_strong
#print axioms resource_minimum_bound
#print axioms entry_le_total
#print axioms entry_zero_off_saturation
#print axioms angle_divisibility
#print axioms odd_angle_data
#print axioms even_angle_data
#print axioms unified_even_exclusion
#print axioms unified_odd_bounds
#print axioms unified_resource_bound
#print axioms three_piece_frontier
#print axioms unified_minimum_bound
#print axioms placement_total_resource
#print axioms placement_budgets
#print axioms placement_cc_total
#print axioms componentSum_total
#print axioms componentSum_root_cost
#print axioms componentSum_split_cost
#print axioms resourceDataOfTables
/-! Round 11: exact local angle-count consumer. Angles are normalized
by pi. The geometric producer supplies positive sectors in cyclic
order; no extra local classification axiom is required. -/

noncomputable def convexCount {m : ℕ} (a : Fin m → ℝ) : ℕ := by
  classical exact ∑ i, if a i < 1 then 1 else 0

noncomputable def reflexCount {m : ℕ} (a : Fin m → ℝ) : ℕ := by
  classical exact ∑ i, if 1 < a i then 1 else 0

noncomputable def flatCount {m : ℕ} (a : Fin m → ℝ) : ℕ := by
  classical exact ∑ i, if a i=1 then 1 else 0

theorem angle_count_total {m : ℕ} (a : Fin m → ℝ) :
    convexCount a+reflexCount a+flatCount a=m := by
  classical
  unfold convexCount reflexCount flatCount
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  calc
    (∑ i : Fin m, (((if a i < 1 then (1:ℕ) else 0)+(if 1 < a i then 1 else 0))+
      (if a i=1 then 1 else 0)))=(∑ _ : Fin m,(1:ℕ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases lt_trichotomy (a i) 1 with h|h|h
      · simp [h,ne_of_lt h,not_lt_of_ge h.le]
      · simp [h]
      · simp [h,ne_of_gt h,not_lt_of_ge h.le]
    _=m := by simp

/-- Large sector counts are bounded by the angle sum; strictness is
forced by any nonflat sector. Conversely, with no reflex sector, the
angle sum is at most the sector count, strictly if a convex one exists. -/
theorem angle_count_constraints {m : ℕ} (a : Fin m → ℝ)
    (ha : ∀ i,0 < a i) :
    ((reflexCount a:ℝ)+(flatCount a:ℝ) ≤ ∑ i,a i) ∧
    (0 < convexCount a+reflexCount a →
      (reflexCount a:ℝ)+(flatCount a:ℝ)<∑ i,a i) ∧
    (reflexCount a=0 → (∑ i,a i) ≤ (m:ℝ)) ∧
    (reflexCount a=0 → 0 < convexCount a → (∑ i,a i) < (m:ℝ)) := by
  classical
  let w : Fin m → ℝ := fun i => if 1 ≤ a i then 1 else 0
  have hw : (∑ i,w i)=(reflexCount a:ℝ)+(flatCount a:ℝ) := by
    unfold reflexCount flatCount
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w]
    rcases lt_trichotomy (a i) 1 with h|h|h
    · simp [not_le_of_gt h,ne_of_lt h,not_lt_of_ge h.le]
    · simp [h]
    · simp [h,h.le,ne_of_gt h]
  have hle (i : Fin m) : w i ≤ a i := by
    dsimp [w]
    split_ifs with h
    · exact h
    · exact (ha i).le
  have hrzero (h : reflexCount a=0) (i : Fin m) : a i ≤ 1 := by
    by_contra hn
    have hi : 1 < a i := lt_of_not_ge hn
    have hpos : (1:ℕ) ≤ reflexCount a := by
      unfold reflexCount
      calc
        1=(if 1 < a i then (1:ℕ) else 0) := by simp [hi]
        _ ≤ ∑ j : Fin m, if 1 < a j then (1:ℕ) else 0 :=
          Finset.single_le_sum (f := fun j : Fin m => if 1 < a j then (1:ℕ) else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hcv (h : 0 < convexCount a) : ∃ i,a i < 1 := by
    by_contra hn
    have hz : convexCount a=0 := by
      unfold convexCount
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (fun hi => hn ⟨i,hi⟩)
    omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [← hw]
    exact Finset.sum_le_sum (fun i _ => hle i)
  · intro h
    have hex : ∃ i,a i ≠ 1 := by
      by_contra hn
      have hall (i : Fin m) : a i=1 := by
        by_contra hi
        exact hn ⟨i,hi⟩
      simp [convexCount,reflexCount,hall] at h
    obtain ⟨i,hi⟩ := hex
    rw [← hw]
    apply Finset.sum_lt_sum (fun i _ => hle i)
    refine ⟨i,Finset.mem_univ _,?_⟩
    dsimp [w]
    rcases lt_or_gt_of_ne hi with hlt|hgt
    · simp [not_le_of_gt hlt,ha i]
    · simp [hgt.le,hgt]
  · intro h
    have hh : (∑ i,a i) ≤ ∑ _ : Fin m,(1:ℝ) :=
      Finset.sum_le_sum (fun i _ => hrzero h i)
    simpa using hh
  · intro h h'
    obtain ⟨i,hi⟩ := hcv h'
    have hh : (∑ i,a i)<∑ _ : Fin m,(1:ℝ) :=
      Finset.sum_lt_sum (fun i _ => hrzero h i) ⟨i,Finset.mem_univ _,hi⟩
    simpa using hh

/-- Actual sector angles imply the complete finite local cases.
The five cases distinguish boundary marks, boundary roots/corners,
straight interior marks, ordinary bends, and interior junctions. -/
theorem boundary_angle_classification {m : ℕ} (a : Fin m → ℝ)
    (ha : ∀ i,0 < a i) (A : ℝ) (hA : (∑ i,a i)=A)
    (hm : 1 ≤ m) (hA1 : A ≤ 1) :
    (convexCount a=m ∧ reflexCount a=0 ∧ flatCount a=0) ∨
      (m=1 ∧ A=1 ∧ convexCount a=0 ∧ reflexCount a=0 ∧ flatCount a=1) := by
  have ht := angle_count_total a
  obtain ⟨hl,hs,_,_⟩ := angle_count_constraints a ha
  rw [hA] at hl hs
  have hbound : reflexCount a+flatCount a ≤ 1 := by
    have hh : ((reflexCount a+flatCount a:ℕ):ℝ) ≤ 1 := by push_cast; linarith
    exact_mod_cast hh
  by_cases hz : reflexCount a+flatCount a=0
  · left
    omega
  · right
    have he : reflexCount a+flatCount a=1 := by omega
    have hcast : (reflexCount a:ℝ)+(flatCount a:ℝ)=1 := by exact_mod_cast he
    have hn : convexCount a+reflexCount a=0 := by
      by_contra hne
      have h := hs (by omega)
      linarith
    have hAeq : A=1 := by linarith
    exact ⟨by omega,hAeq,by omega,by omega,by omega⟩

theorem interior_angle_classification {m : ℕ} (a : Fin m → ℝ)
    (ha : ∀ i,0 < a i) (hA : (∑ i,a i)=2) (hm : 2 ≤ m) :
    (m=2 ∧ convexCount a=0 ∧ reflexCount a=0 ∧ flatCount a=2) ∨
    (m=2 ∧ convexCount a=1 ∧ reflexCount a=1 ∧ flatCount a=0) ∨
    (3 ≤ m ∧ ((convexCount a=m ∧ reflexCount a=0 ∧ flatCount a=0) ∨
      (convexCount a=m-1 ∧ reflexCount a=1 ∧ flatCount a=0) ∨
      (convexCount a=m-1 ∧ reflexCount a=0 ∧ flatCount a=1))) := by
  have ht := angle_count_total a
  obtain ⟨hl,hs,hu,hus⟩ := angle_count_constraints a ha
  rw [hA] at hl hs hu hus
  have hb : reflexCount a+flatCount a ≤ 2 := by
    have h : ((reflexCount a+flatCount a:ℕ):ℝ) ≤ 2 := by push_cast; linarith
    exact_mod_cast h
  by_cases hbig : reflexCount a+flatCount a=2
  · left
    have hcast : (reflexCount a:ℝ)+(flatCount a:ℝ)=2 := by exact_mod_cast hbig
    have hz : convexCount a+reflexCount a=0 := by
      by_contra hne
      have h := hs (by omega)
      linarith
    omega
  · have hb' : reflexCount a+flatCount a ≤ 1 := by omega
    by_cases he : m=2
    · right
      left
      have hr : reflexCount a ≠ 0 := by
        intro hz
        have hc : 0 < convexCount a := by omega
        have hh := hus hz hc
        rw [he] at hh
        norm_num at hh
      omega
    · right
      right
      omega

/-- Local geometric input shared with A. The sector count excludes the
exterior wedge; the degree includes the two exterior boundary rays. -/
structure WedgeInput (n : ℕ) where
  degree : ℕ
  sectors : ℕ
  onBoundary : Bool
  atCorner : Bool
  angle : Fin sectors → ℝ
  degree_ge : 2 ≤ degree
  count_eq : sectors+(if onBoundary then 1 else 0)=degree
  corner_boundary : atCorner=true → onBoundary=true
  positive : ∀ i,0 < angle i
  total : (∑ i,angle i)=if onBoundary then
    (if atCorner then 1-2/(n:ℝ) else 1) else 2

namespace WedgeInput

def target {n : ℕ} (W : WedgeInput n) : ℕ := if W.atCorner then 1 else 0
def resource {n : ℕ} (W : WedgeInput n) : ℕ := W.degree-2
def inward {n : ℕ} (W : WedgeInput n) : ℕ := if W.onBoundary then W.resource else 0
def excess {n : ℕ} (W : WedgeInput n) : ℕ := if W.onBoundary then 0 else W.resource
def root {n : ℕ} (W : WedgeInput n) : ℕ :=
  if W.onBoundary && !W.atCorner && decide (0 < W.resource) then 1 else 0
def split {n : ℕ} (W : WedgeInput n) : ℕ :=
  if W.atCorner && decide (0 < W.resource) then 1 else 0
noncomputable def cv {n : ℕ} (W : WedgeInput n) := convexCount W.angle
noncomputable def rf {n : ℕ} (W : WedgeInput n) := reflexCount W.angle
noncomputable def flat {n : ℕ} (W : WedgeInput n) : ℕ := by
  classical exact if !W.onBoundary && decide (3 ≤ W.degree) && decide (flatCount W.angle=1)
    then 1 else 0
noncomputable def convexJunction {n : ℕ} (W : WedgeInput n) : ℕ := by
  classical exact if !W.onBoundary && decide (3 ≤ W.degree) && decide (W.cv=W.sectors)
    then 1 else 0

theorem local_budget {n : ℕ} (W : WedgeInput n) :
    W.resource=W.inward+W.excess ∧ W.root+W.split ≤ W.inward ∧ W.split ≤ W.target := by
  have hb := W.corner_boundary
  unfold inward excess root split target
  cases hs : W.onBoundary <;> cases hc : W.atCorner <;>
    simp_all <;> (try split_ifs) <;> omega

theorem local_count {n : ℕ} (hn : 3 ≤ n) (W : WedgeInput n) :
    W.convexJunction+W.flat ≤ W.excess ∧
    W.cv=W.rf+W.target+W.resource+W.root+2*W.convexJunction+W.flat := by
  classical
  have hd := W.degree_ge
  have hm := W.count_eq
  have ht := W.total
  have hc := W.corner_boundary
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  cases hb : W.onBoundary
  · have hnot : W.atCorner=false := by
      cases h : W.atCorner
      · rfl
      · simp [h,hb] at hc
    simp [hb] at hm ht
    have hcases := interior_angle_classification W.angle W.positive ht (by omega)
    rcases hcases with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨hdeg,h|h|h⟩
    all_goals
      try rcases h with ⟨h2,h3,h4⟩
      unfold convexJunction flat cv rf excess target root resource
      simp_all; (try split_ifs) <;> omega
  · simp [hb] at hm ht
    cases hk : W.atCorner
    · simp [hk] at ht
      have hcases := boundary_angle_classification W.angle W.positive 1 ht (by omega) le_rfl
      rcases hcases with ⟨h1,h2,h3⟩|⟨h1,_,h2,h3,h4⟩
      · have hgt : 0 < W.resource := by
          by_contra hz
          have h2' : W.degree=2 := by unfold resource at hz; omega
          have hs : W.sectors=1 := by omega
          have hsum := angle_count_constraints W.angle W.positive
          have h := hsum.2.2.2 h2 (by omega)
          rw [ht,hs] at h
          norm_num at h
        unfold convexJunction flat cv rf excess target root resource
        have hd' : 0 < W.degree-2 := hgt
        simp_all; try split_ifs; omega
      · have hdeg : W.degree=2 := by omega
        unfold convexJunction flat cv rf excess target root resource
        simp_all
    · simp [hk] at ht
      have hlt : 1-2/(n:ℝ) < 1 := by linarith [div_pos (by norm_num : (0:ℝ) < 2) hnR]
      have hcases := boundary_angle_classification W.angle W.positive _ ht (by omega) hlt.le
      rcases hcases with ⟨h1,h2,h3⟩|⟨_,he,_,_,_⟩
      · unfold convexJunction flat cv rf excess target root resource
        simp_all; omega
      · linarith

/-- No genuine sector implies a zero table row, even though the
physical straight-mark vertex must stay in Euler and handshake. -/
theorem zero_row {n : ℕ} (hn : 3 ≤ n) (W : WedgeInput n) (hz : W.cv+W.rf=0) :
    W.target=0 ∧ W.resource=0 ∧ W.root=0 ∧ W.flat=0 ∧ W.split=0 ∧
      W.convexJunction=0 ∧ W.cv=0 ∧ W.rf=0 := by
  have h := (local_count hn W).2
  have hb := (local_budget W).2.2
  omega

end WedgeInput

/-- Constructor of the existing PlacementTable, not a second table
format. All local budget/CC fields now follow from positive angle
sums and actual degree. Euler, handshake and the two-root lemma are
supplied by the finite mesh consumer. -/
noncomputable def placementOfWedges {V : Type*} [Fintype V] (n k : ℕ)
    (hn : 3 ≤ n) (W : V → WedgeInput n) (edges : ℕ)
    (hTarget : (∑ v,(W v).target)=n)
    (hEuler : edges+1=Fintype.card V+k)
    (hHandshake : (∑ v,(W v).degree)=2*edges)
    (hRoots : 2 ≤ (∑ v,(W v).root)+(∑ v,(W v).split)) :
    PlacementTable V n k where
  target v := (W v).target
  resource v := (W v).resource
  inward v := (W v).inward
  excess v := (W v).excess
  root v := (W v).root
  split v := (W v).split
  flat v := (W v).flat
  convexJunction v := (W v).convexJunction
  cv v := (W v).cv
  rf v := (W v).rf
  edges := edges
  totalTarget := hTarget
  meshEuler := hEuler
  meshHandshake := by
    rw [← hHandshake]
    apply Finset.sum_congr rfl
    intro v _
    have h := (W v).degree_ge
    unfold WedgeInput.resource
    omega
  resourceSplit v := (WedgeInput.local_budget (W v)).1
  rootBudget v := (WedgeInput.local_budget (W v)).2.1
  splitBudget v := (WedgeInput.local_budget (W v)).2.2
  flatBudget v := (WedgeInput.local_count hn (W v)).1
  localCC v := (WedgeInput.local_count hn (W v)).2
  twoRoots := hRoots

#print axioms angle_count_total
#print axioms angle_count_constraints
#print axioms boundary_angle_classification
#print axioms interior_angle_classification
#print axioms WedgeInput.local_budget
#print axioms WedgeInput.local_count
#print axioms WedgeInput.zero_row
#print axioms placementOfWedges

/-- Extend a true-vertex component label to the full physical vertex
set without adding fake isolated VD components. All omitted counts
are zero, so the component sums are exactly preserved. -/
noncomputable def extendComponent {V I : Type*} (keep : V → Prop)
    (label : {v // keep v} → I) (defaultLabel : I) : V → I := by
  classical exact fun v => if h : keep v then label ⟨v,h⟩ else defaultLabel

theorem componentSum_extend {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]
    (keep : V → Prop) [DecidablePred keep]
    (label : {v // keep v} → I) (defaultLabel : I) (f : V → ℕ)
    (hz : ∀ v, ¬keep v → f v=0) (i : I) :
    componentSum (extendComponent keep label defaultLabel) f i =
      componentSum label (fun v => f v.1) i := by
  classical
  unfold componentSum
  rw [Finset.sum_filter,Finset.sum_filter]
  rw [← Fintype.sum_subtype_add_sum_subtype keep]
  have hzero : (∑ v : {v // ¬keep v},
      if extendComponent keep label defaultLabel v.1=i then f v.1 else 0)=0 := by
    apply Finset.sum_eq_zero
    intro v _
    simp [hz v.1 v.2]
  rw [hzero,add_zero]
  apply Finset.sum_congr rfl
  intro v _
  simp [extendComponent,v.2]

#print axioms componentSum_extend

/-- The actual sector sum gives the signed turning charge on every
physical vertex, including the zero row. Scaling by 2*n is deferred
to the common intrinsic-corner correspondence. -/
theorem WedgeInput.defect_sum {n : ℕ} (W : WedgeInput n) :
    (∑ i, (1-W.angle i))=(W.resource:ℝ)+2*(W.target:ℝ)/(n:ℝ) := by
  have hd : (W.resource:ℝ)+2=(W.degree:ℝ) := by
    exact_mod_cast (show W.resource+2=W.degree by
      unfold WedgeInput.resource
      have h := W.degree_ge
      omega)
  have hm := W.count_eq
  have ht := W.total
  have hc := W.corner_boundary
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  cases hb : W.onBoundary
  · have hk : W.atCorner=false := by
      cases h : W.atCorner
      · rfl
      · simp [h,hb] at hc
    simp [hb] at hm ht
    have hmr : (W.sectors:ℝ)=W.degree := by exact_mod_cast hm
    rw [ht]
    simp [WedgeInput.target,hk]; linarith
  · simp [hb] at hm ht
    have hmr : (W.sectors:ℝ)+1=W.degree := by exact_mod_cast hm
    cases hk : W.atCorner
    · simp [hk] at ht
      rw [ht]
      simp [WedgeInput.target,hk]; linarith
    · simp [hk] at ht
      rw [ht]
      simp [WedgeInput.target,hk]; linarith

/-- On a true vertex the local degree equation follows from sector
classification. Straight marks are excluded only from the VD graph. -/
theorem WedgeInput.true_degree {n : ℕ} (hn : 3 ≤ n) (W : WedgeInput n)
    (htrue : 0 < W.cv+W.rf) :
    W.cv+W.rf+W.target+W.root+W.flat=W.resource+2 ∧
      (W.target=0 → 2 ≤ W.cv+W.rf) := by
  classical
  have hd := W.degree_ge
  have hm := W.count_eq
  have ht := W.total
  have hc := W.corner_boundary
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  cases hb : W.onBoundary
  · have hk : W.atCorner=false := by
      cases h : W.atCorner
      · rfl
      · simp [h,hb] at hc
    simp [hb] at hm ht
    have hcases := interior_angle_classification W.angle W.positive ht (by omega)
    rcases hcases with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨hdeg,h|h|h⟩
    all_goals
      try rcases h with ⟨h2,h3,h4⟩
      unfold WedgeInput.cv WedgeInput.rf at htrue
      unfold WedgeInput.cv WedgeInput.rf WedgeInput.target WedgeInput.root
        WedgeInput.flat WedgeInput.resource
      simp_all <;> omega
  · simp [hb] at hm ht
    unfold WedgeInput.cv WedgeInput.rf at htrue
    cases hk : W.atCorner
    · simp [hk] at ht
      have hcases := boundary_angle_classification W.angle W.positive 1 ht (by omega) le_rfl
      rcases hcases with ⟨h1,h2,h3⟩|⟨_,_,h1,h2,h3⟩
      · have hgt : 0 < W.degree-2 := by
          by_contra hz
          have hd2 : W.degree=2 := by omega
          have hs : W.sectors=1 := by omega
          have hsum := angle_count_constraints W.angle W.positive
          have h := hsum.2.2.2 h2 (by omega)
          rw [ht,hs] at h
          norm_num at h
        unfold WedgeInput.cv WedgeInput.rf WedgeInput.target WedgeInput.root WedgeInput.flat
          WedgeInput.resource
        simp_all; omega
      · simp_all
    · simp [hk] at ht
      have hlt : 1-2/(n:ℝ) < 1 := by linarith [div_pos (by norm_num : (0:ℝ) < 2) hnR]
      have hcases := boundary_angle_classification W.angle W.positive _ ht (by omega) hlt.le
      rcases hcases with ⟨h1,h2,h3⟩|⟨_,he,_,_,_⟩
      · unfold WedgeInput.cv WedgeInput.rf WedgeInput.target WedgeInput.root WedgeInput.flat
          WedgeInput.resource
        simp_all <;> omega
      · linarith

#print axioms WedgeInput.defect_sum
#print axioms WedgeInput.true_degree

end DudeneyReflections.E.Round7
