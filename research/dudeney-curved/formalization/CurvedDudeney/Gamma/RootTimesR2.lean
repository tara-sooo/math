import CurvedDudeney.Gamma.RoundTwoImpl

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Gamma
open Set

/-! Actual first-hit times. The only recurrence premise is that the
specified owner/phase/arc is visited arbitrarily late. -/

def leastHit (P : ℕ → Prop) (H : ∀ n, ∃ j, n ≤ j ∧ P j) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (H n)

theorem leastHit_spec (P : ℕ → Prop) (H : ∀ n, ∃ j, n ≤ j ∧ P j) (n : ℕ) :
    n ≤ leastHit P H n ∧ P (leastHit P H n) := by
  classical
  exact Nat.find_spec (H n)

theorem leastHit_min (P : ℕ → Prop) (H : ∀ n, ∃ j, n ≤ j ∧ P j)
    (n j : ℕ) (hj : n ≤ j) (hp : P j) : leastHit P H n ≤ j := by
  classical
  exact Nat.find_min' (H n) ⟨hj,hp⟩

def hitTimes (P : ℕ → Prop) (H : ∀ n, ∃ j, n ≤ j ∧ P j) (N : ℕ) :
    ℕ → ℕ
  | 0 => leastHit P H N
  | n+1 => leastHit P H (hitTimes P H N n+1)

theorem hitTimes_strict (P : ℕ → Prop) (H : ∀ n, ∃ j, n ≤ j ∧ P j) (N : ℕ) :
    StrictMono (hitTimes P H N) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := (leastHit_spec P H (hitTimes P H N n+1)).1
  change hitTimes P H N n < leastHit P H (hitTimes P H N n+1)
  omega

theorem hitTimes_hit (P : ℕ → Prop) (H : ∀ n, ∃ j, n ≤ j ∧ P j) (N n : ℕ) :
    P (hitTimes P H N n) := by
  cases n with
  | zero => exact (leastHit_spec P H N).2
  | succ n => exact (leastHit_spec P H (hitTimes P H N n+1)).2

theorem hitTimes_initial (P : ℕ → Prop) (H : ∀ n, ∃ j, n ≤ j ∧ P j) (N : ℕ) :
    N ≤ hitTimes P H N 0 :=
  (leastHit_spec P H N).1

theorem hitTimes_first (P : ℕ → Prop) (H : ∀ n, ∃ j, n ≤ j ∧ P j)
    (N n j : ℕ) (h₁ : hitTimes P H N n < j) (h₂ : j < hitTimes P H N (n+1)) :
    ¬ P j := by
  intro hp
  have h := leastHit_min P H (hitTimes P H N n+1) j (by omega) hp
  change hitTimes P H N (n+1) ≤ j at h
  omega

theorem hitTimes_ge_index (P : ℕ → Prop) (H : ∀ n, ∃ j, n ≤ j ∧ P j)
    (N n : ℕ) : n ≤ hitTimes P H N n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := hitTimes_strict P H N (Nat.lt_succ_self n)
    change hitTimes P H N n < hitTimes P H N (n+1) at h
    change n+1 ≤ hitTimes P H N (n+1)
    omega

theorem hitTimes_complete (P : ℕ → Prop) (H : ∀ n, ∃ j, n ≤ j ∧ P j)
    (N j : ℕ) (hj : N ≤ j) (hp : P j) :
    ∃ k, hitTimes P H N k = j := by
  classical
  have hex : ∃ k, j ≤ hitTimes P H N k := ⟨j,hitTimes_ge_index P H N j⟩
  let k := Nat.find hex
  have hk : j ≤ hitTimes P H N k := Nat.find_spec hex
  have hm (m : ℕ) (h : m < k) : ¬ j ≤ hitTimes P H N m := Nat.find_min hex h
  refine ⟨k,le_antisymm ?_ hk⟩
  cases he : k with
  | zero =>
    exact leastHit_min P H N j hj hp
  | succ n =>
    have hn : n < k := by rw [he]; omega
    have hprev : hitTimes P H N n < j := lt_of_not_ge (hm n hn)
    exact leastHit_min P H (hitTimes P H N n+1) j (by omega) hp

/-- The root predicate retains owner, next color, and the actual carrier,
not simply membership in a projected abstract graph. -/
def RootHit {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R)
    (v : Fin C.graph.vertexCount) (c : Placement) (j : ℕ) : Prop :=
  (R.visit j).next = c ∧
    (R.visit j).atPoint.owner = (C.graph.arc v).owner ∧
    (R.visit j).atPoint.point ∈ (C.graph.arc v).arc.carrier

/-- Proposed explicit phase-resolved recurrence premise. MaterialCertificate
currently gives density without distinguishing the next color. -/
def RootPhaseDense {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R)
    (v : Fin C.graph.vertexCount) (c : Placement) : Prop :=
  ∀ n, closure {p : Plane | ∃ j : ℕ, n ≤ j ∧ RootHit C v c j ∧
    p = (R.visit j).atPoint.point} = (C.graph.arc v).arc.carrier

structure RootVisitTimes {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R)
    (v : Fin C.graph.vertexCount) (c : Placement) (N : ℕ) where
  time : ℕ → ℕ
  initialLe : N ≤ time 0
  strictTime : StrictMono time
  hits : ∀ n, RootHit C v c (time n)
  firstReturn : ∀ n j, time n < j → j < time (n+1) → ¬ RootHit C v c j
  complete : ∀ j, N ≤ j → RootHit C v c j → ∃ n, time n=j
  simple : Function.Injective (fun n => (R.visit (time n)).atPoint.point)
  denseTails : ∀ n, closure (Set.range (fun j => (R.visit (time (n+j))).atPoint.point)) =
    (C.graph.arc v).arc.carrier

theorem rootHit_frequent {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R) (v : Fin C.graph.vertexCount)
    (c : Placement) (H : RootPhaseDense C v c) :
    ∀ n, ∃ j, n ≤ j ∧ RootHit C v c j := by
  intro n
  by_contra hn
  have he : {p : Plane | ∃ j : ℕ, n ≤ j ∧ RootHit C v c j ∧
      p = (R.visit j).atPoint.point} = ∅ := by
    ext p
    constructor
    · rintro ⟨j,hj,hp,_⟩
      exact (hn ⟨j,hj,hp⟩).elim
    · simp
  have hd := H n
  rw [he,closure_empty] at hd
  exact (arc_carrier_nonempty (C.graph.arc v).arc).ne_empty hd.symm

def rootVisitTimes_of_phaseDense {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R) (v : Fin C.graph.vertexCount)
    (c : Placement) (N : ℕ) (H : RootPhaseDense C v c) :
    RootVisitTimes C v c N := by
  let P := RootHit C v c
  let hf := rootHit_frequent C v c H
  let T := hitTimes P hf N
  have hm : StrictMono T := hitTimes_strict P hf N
  have hp : ∀ n, RootHit C v c (T n) := hitTimes_hit P hf N
  refine ⟨T,hitTimes_initial P hf N,hm,hp,hitTimes_first P hf N,
    hitTimes_complete P hf N,?_,?_⟩
  · intro m n he
    apply hm.injective
    apply R.injective
    apply Beta.state_eq
    · exact Beta.intrinsic_eq ((hp m).2.1.trans (hp n).2.1.symm) he
    · exact (hp m).1.trans (hp n).1.symm
  · intro n
    have he : Set.range (fun j => (R.visit (T (n+j))).atPoint.point) =
        {p : Plane | ∃ j : ℕ, T n ≤ j ∧ RootHit C v c j ∧
          p = (R.visit j).atPoint.point} := by
      ext p
      constructor
      · rintro ⟨k,rfl⟩
        exact ⟨T (n+k),hm.monotone (by omega),hp _,rfl⟩
      · rintro ⟨j,hj,hjP,rfl⟩
        have hN : N ≤ T n := (hitTimes_initial P hf N).trans (hm.monotone (Nat.zero_le n))
        obtain ⟨k,hk⟩ := hitTimes_complete P hf N j (hN.trans hj) hjP
        have hnk : n ≤ k := by
          by_contra! h
          have hlt := hm h
          change T k < T n at hlt
          change T k = j at hk
          omega
        refine ⟨k-n,?_⟩
        change (R.visit (T (n+(k-n)))).atPoint.point = (R.visit j).atPoint.point
        have hsum : n+(k-n)=k := by omega
        change T k = j at hk
        rw [hsum,hk]
    rw [he]
    exact H (T n)

/-- Every least return has an original ray word of even length; there
is no claim yet that the words take only two distinct values. -/
theorem actual_first_return_words {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R) (v : Fin C.graph.vertexCount)
    (c : Placement) (H : RootPhaseDense C v c) :
    ∃ (N : ℕ) (T : RootVisitTimes C v c N), ∀ n, ∃ es : List (OrientedEdge C.graph),
      T.time (n+1) = T.time n + es.length ∧
      ActualWord C.toRecurrentCore (T.time n) es ∧
      es.length % 2 = 0 ∧
      (R.visit (T.time (n+1))).atPoint.point =
        wordMap C.graph es (R.visit (T.time n)).atPoint.point := by
  obtain ⟨N,hN⟩ := actual_word_exists C
  let T := rootVisitTimes_of_phaseDense C v c N H
  refine ⟨N,T,?_⟩
  intro n
  have hn : N ≤ T.time n := T.initialLe.trans (T.strictTime.monotone (Nat.zero_le n))
  obtain ⟨es,hl,hw⟩ := hN (T.time n) hn (T.time (n+1)-T.time n)
  have hs : T.time n < T.time (n+1) := T.strictTime (Nat.lt_succ_self n)
  have he : T.time (n+1)=T.time n+es.length := by
    calc
      T.time (n+1) = T.time n + (T.time (n+1)-T.time n) :=
        (Nat.add_sub_of_le hs.le).symm
      _ = T.time n + es.length := congrArg (fun k : ℕ => T.time n+k) hl.symm
  refine ⟨es,he,hw,?_,?_⟩
  · apply actual_return_length_even R (T.time n) es.length
    rw [← he,(T.hits (n+1)).1,(T.hits n).1]
  · calc
      (R.visit (T.time (n+1))).atPoint.point =
          (R.visit (T.time n+es.length)).atPoint.point :=
        congrArg (fun k : ℕ => (R.visit k).atPoint.point) he
      _ = wordMap C.graph es (R.visit (T.time n)).atPoint.point :=
        actual_word_transport C.toRecurrentCore (T.time n) es hw

/-! Parameter equivalences follow from the actual isometric image
equality. No new branch order premise is required for this field. -/

def arcTransportParameter (a b : Arc) (f : Plane ≃ᵢ Plane)
    (h : f '' a.carrier = b.carrier) (t : ArcParam) : ArcParam :=
  (arcChart b).symm ⟨f (a.point t),by rw [← h]; exact ⟨_,⟨t,rfl⟩,rfl⟩⟩

theorem arcTransportParameter_actual (a b : Arc) (f : Plane ≃ᵢ Plane)
    (h : f '' a.carrier = b.carrier) (t : ArcParam) :
    b.point (arcTransportParameter a b f h t) = f (a.point t) :=
  congrArg Subtype.val ((arcChart b).apply_symm_apply _)

theorem arcTransportParameter_injective (a b : Arc) (f : Plane ≃ᵢ Plane)
    (h : f '' a.carrier = b.carrier) :
    Function.Injective (arcTransportParameter a b f h) := by
  intro s t he
  apply a.injective
  apply f.injective
  rw [← arcTransportParameter_actual a b f h s,← arcTransportParameter_actual a b f h t,he]

theorem arcTransportParameter_surjective (a b : Arc) (f : Plane ≃ᵢ Plane)
    (h : f '' a.carrier = b.carrier) :
    Function.Surjective (arcTransportParameter a b f h) := by
  intro t
  have ht : b.point t ∈ b.carrier := ⟨t,rfl⟩
  rw [← h] at ht
  obtain ⟨_,⟨s,rfl⟩,he⟩ := ht
  exact ⟨s,b.injective ((arcTransportParameter_actual a b f h s).trans he)⟩

theorem arcTransportParameter_continuous (a b : Arc) (f : Plane ≃ᵢ Plane)
    (h : f '' a.carrier = b.carrier) :
    Continuous (arcTransportParameter a b f h) :=
  (arcChart b).symm.continuous.comp ((f.continuous.comp a.continuous).subtype_mk _)

def branchParameterOfExchange (E : Exchange) (b : Bool) : ArcParameter ≃ ArcParameter :=
  Equiv.ofBijective (arcTransportParameter (E.domain b) (E.range b)
    (E.branchMap b) (E.imageEq b))
    ⟨arcTransportParameter_injective _ _ _ _,arcTransportParameter_surjective _ _ _ _⟩

theorem branchParameterOfExchange_order (E : Exchange) (b : Bool) :
    StrictMono (branchParameterOfExchange E b) ∨ StrictAnti (branchParameterOfExchange E b) :=
  (arcTransportParameter_continuous (E.domain b) (E.range b) (E.branchMap b)
    (E.imageEq b)).strictMono_of_inj_boundedOrder'
    (arcTransportParameter_injective (E.domain b) (E.range b) (E.branchMap b) (E.imageEq b))

theorem branchParameterOfExchange_actual (E : Exchange) (b : Bool) (t : ArcParameter) :
    E.branchMap b ((E.domain b).point t) =
      (E.range b).point (branchParameterOfExchange E b t) :=
  (arcTransportParameter_actual (E.domain b) (E.range b) (E.branchMap b) (E.imageEq b) t).symm

end CurvedDudeney.Gamma
