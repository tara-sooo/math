import CurvedDudeney.Gamma.EnumerationFree.FiniteStage

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Gamma
open EnumerationFree
open scoped Classical

section Alternating

variable {X : Type} {C I : X → X} {x : X}
  (p : Delta.FirstStop C I x)

/-- Equal-phase repeated states can be propagated back to the initial
endpoint. A first-stop path cannot return to that endpoint. -/
private theorem no_repeat_same_phase
    (hC : Function.Involutive C) (hI : Function.Involutive I) (freeC : ∀ y, C y ≠ y) (hx : I x=x)
    (j k : ℕ) (hjk : j<k) (hk : k ≤ p.length)
    (hpar : j%2=k%2)
    (he : Delta.alternatingWalk C I x j=Delta.alternatingWalk C I x k) : False := by
  induction j generalizing k with
  | zero =>
    have hfix : I (Delta.alternatingWalk C I x k)=Delta.alternatingWalk C I x k := by
      rw [← he,Delta.alternatingWalk_zero,hx]
    by_cases hlt : k<p.length
    · exact p.interior k (by omega) hlt hfix
    · have hlen : k=p.length := by omega
      subst k
      exact p.end_ne hC hI freeC (by simpa [Delta.alternatingWalk_zero] using he.symm)
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hphase : j%2=k%2 := by omega
      rw [Delta.alternatingWalk_step,Delta.alternatingWalk_step] at he
      by_cases h : j%2=0
      · have hk0 : k%2=0 := by omega
        simp only [if_pos h,if_pos hk0] at he
        exact ih k (by omega) (by omega) hphase (hC.injective he)
      · have hk0 : k%2 ≠ 0 := by omega
        simp only [if_neg h,if_neg hk0] at he
        exact ih k (by omega) (by omega) hphase (hI.injective he)

/-- Opposite-phase repetition would force a fixed middle congruence
or a fixed interior overlap, by shrinking the repeated interval. -/
private theorem no_repeat_opposite_phase
    (hC : Function.Involutive C) (hI : Function.Involutive I) (freeC : ∀ y, C y ≠ y)
    (j k : ℕ) (hjk : j<k) (hk : k ≤ p.length)
    (hpar : j%2 ≠ k%2)
    (he : Delta.alternatingWalk C I x j=Delta.alternatingWalk C I x k) : False := by
  by_cases hadj : k=j+1
  · subst k
    rw [Delta.alternatingWalk_step] at he
    by_cases h : j%2=0
    · exact freeC _ (by simpa [h] using he.symm)
    · exact p.interior j (by omega) (by omega) (by simpa [h] using he.symm)
  · have hk1 : k-1+1=k := by omega
    have hp : j%2=(k-1)%2 := by omega
    have hstep :
        Delta.alternatingWalk C I x k =
          if (k-1)%2=0 then C (Delta.alternatingWalk C I x (k-1))
          else I (Delta.alternatingWalk C I x (k-1)) := by
      conv_lhs => rw [← hk1]
      exact Delta.alternatingWalk_step C I x (k-1)
    have hnew : Delta.alternatingWalk C I x (j+1)=
        Delta.alternatingWalk C I x (k-1) := by
      rw [Delta.alternatingWalk_step]
      by_cases h : j%2=0
      · have hk0 : (k-1)%2=0 := by omega
        rw [if_pos h,he,hstep,if_pos hk0,hC]
      · have hk0 : (k-1)%2 ≠ 0 := by omega
        rw [if_neg h,he,hstep,if_neg hk0,hI]
    exact no_repeat_opposite_phase hC hI freeC (j+1) (k-1) (by omega)
      (by omega) (by omega) hnew
termination_by k-j
decreasing_by omega

/-- A first-stop path in an arbitrary state space is simple. Finiteness
of the state space is unnecessary once the return is known. -/
theorem firstStop_noRepeat
    (hC : Function.Involutive C) (hI : Function.Involutive I) (freeC : ∀ y, C y ≠ y) (hx : I x=x)
    (j k : ℕ) (hj : j ≤ p.length) (hk : k ≤ p.length)
    (he : Delta.alternatingWalk C I x j=Delta.alternatingWalk C I x k) :
    j=k := by
  have hlt (a b : ℕ) (hab : a<b) (hb : b ≤ p.length)
      (hh : Delta.alternatingWalk C I x a=Delta.alternatingWalk C I x b) : False := by
    by_cases hp : a%2=b%2
    · exact no_repeat_same_phase p hC hI freeC hx a b hab hb hp hh
    · exact no_repeat_opposite_phase p hC hI freeC a b hab hb hp hh
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact hlt j k h hk he
  · exact hlt k j h hj he.symm

/-- Every congruence link at a path state stays in the path. -/
theorem firstStop_congruent_closed (hC : Function.Involutive C) (j : ℕ) (hj : j ≤ p.length) :
    ∃ k ≤ p.length, Delta.alternatingWalk C I x k =
      C (Delta.alternatingWalk C I x j) := by
  have ho := p.odd
  by_cases h : j%2=0
  · exact ⟨j+1,by omega,by rw [Delta.alternatingWalk_step,if_pos h]⟩
  · have h0 : (j-1)%2=0 := by omega
    have he : j-1+1=j := by omega
    have hs : Delta.alternatingWalk C I x j=C (Delta.alternatingWalk C I x (j-1)) := by
      conv_lhs => rw [← he]
      rw [Delta.alternatingWalk_step,if_pos h0]
    exact ⟨j-1,by omega,by rw [hs,hC]⟩

/-- Every overlap link at a path state stays in the path, including
the fixed degree-one endpoints. -/
theorem firstStop_overlap_closed (hI : Function.Involutive I) (hx : I x=x) (j : ℕ) (hj : j ≤ p.length) :
    ∃ k ≤ p.length, Delta.alternatingWalk C I x k =
      I (Delta.alternatingWalk C I x j) := by
  by_cases hz : j=0
  · subst j
    exact ⟨0,by omega,by rw [Delta.alternatingWalk_zero,hx]⟩
  by_cases hl : j=p.length
  · subst j
    exact ⟨p.length,le_rfl,p.last.symm⟩
  by_cases h : j%2=0
  · have h0 : (j-1)%2 ≠ 0 := by omega
    have he : j-1+1=j := by omega
    have hs : Delta.alternatingWalk C I x j=I (Delta.alternatingWalk C I x (j-1)) := by
      conv_lhs => rw [← he]
      rw [Delta.alternatingWalk_step,if_neg h0]
    exact ⟨j-1,by omega,by rw [hs,hI]⟩
  · exact ⟨j+1,by omega,by rw [Delta.alternatingWalk_step,if_neg h]⟩

end Alternating

section FiniteSaturation
variable {X : Type} (C I : X → X) (P : Finset X)
  (paths : ∀ q : P, Delta.FirstStop C I q.val)

/-- The finite saturated union is formed from paths, not by refining
an infinite carrier or listing all possible point states. -/
def passPathUnion : Finset X :=
  P.attach.biUnion fun q =>
    (Finset.range ((paths q).length+1)).image (Delta.alternatingWalk C I q.val)

theorem mem_passPathUnion (y : X) :
    y ∈ passPathUnion C I P paths ↔
      ∃ q : P, ∃ j ≤ (paths q).length, Delta.alternatingWalk C I q.val j=y := by
  classical
  unfold passPathUnion
  constructor
  · intro hy
    obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hq
    have hh := Finset.mem_range.mp hj
    exact ⟨q,j,by omega,he⟩
  · rintro ⟨q,j,hj,he⟩
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_attach _ _,
      Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),he⟩⟩

theorem passPathUnion_closed (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hP : ∀ q∈P, I q=q) (y : X) (hy : y∈passPathUnion C I P paths) :
    C y∈passPathUnion C I P paths ∧ I y∈passPathUnion C I P paths := by
  obtain ⟨q,j,hj,he⟩ := (mem_passPathUnion C I P paths y).mp hy
  obtain ⟨k,hk,hc⟩ := firstStop_congruent_closed (paths q) hC j hj
  obtain ⟨l,hl,hi⟩ := firstStop_overlap_closed (paths q) hI (hP q.val q.property) j hj
  exact ⟨(mem_passPathUnion C I P paths _).mpr ⟨q,k,hk,hc.trans (congrArg C he)⟩,
    (mem_passPathUnion C I P paths _).mpr ⟨q,l,hl,hi.trans (congrArg I he)⟩⟩

end FiniteSaturation

section ActualCarrier
variable {D : Three} {J : Incidence D} {F : Skeleton J}
  {W : WholeArcPartition F}

/-- The intrinsic coordinate is unchanged by the congruence link. -/
def carrierC (x : CarrierState W) : CarrierState W :=
  { x with placement := x.placement.other }

theorem carrierC_involutive : Function.Involutive (@carrierC D J F W) := by
  rintro ⟨c,i,p,hs,hi⟩
  cases c <;> rfl

theorem carrierC_ne (x : CarrierState W) : carrierC x ≠ x := by
  intro he
  have hp := congrArg CarrierState.placement he
  rcases x with ⟨c,i,p,hs,hi⟩
  cases c <;> contradiction

theorem carrierC_exact (x y : CarrierState W) :
    carrierCongruence x y ↔ y=carrierC x := by
  constructor
  · rintro ⟨hc,hi,hp⟩
    rcases x with ⟨c,i,p,hs,hopen⟩
    rcases y with ⟨c',i',p',hs',hopen'⟩
    dsimp at hc hi hp
    subst c'
    subst i'
    subst p'
    rfl
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩

theorem carrierOverlap_symm {x y : CarrierState W}
    (h : carrierOverlap x y) : carrierOverlap y x :=
  ⟨h.1.symm,Ne.symm h.2.1,h.2.2.symm⟩

/-- Convert a finite return of the actual point graph into the exact
shared itinerary, including its non-repetition requirement. The
regular overlap involution and its terminal characterization are
the local geometric inputs. -/
def openItinerary_of_firstStop (I : CarrierState W → CarrierState W)
    (hI : Function.Involutive I)
    (hfix : ∀ x, I x=x ↔ carrierPass x ∨ carrierExterior x)
    (hoverlap : ∀ x, I x ≠ x → carrierOverlap x (I x))
    (x : CarrierState W) (hx : carrierPass x ∨ carrierExterior x)
    (p : Delta.FirstStop carrierC I x) : OpenItinerary x where
  length := p.length
  positive := by have := p.odd; omega
  state := Delta.alternatingWalk carrierC I x
  start := Delta.alternatingWalk_zero _ _ _
  step := by
    intro j hj
    rw [Delta.alternatingWalk_step]
    by_cases he : j%2=0
    · rw [if_pos he,if_pos he]
      exact (carrierC_exact _ _).mpr rfl
    · rw [if_neg he,if_neg he]
      exact hoverlap _ (p.interior j (by omega) hj)
  interiorRegular := by
    intro j hj0 hj
    have hn := p.interior j hj0 hj
    exact ⟨fun h => hn ((hfix _).mpr (Or.inl h)),
      fun h => hn ((hfix _).mpr (Or.inr h))⟩
  stop := (hfix _).mp p.last
  noRepeat := firstStop_noRepeat p carrierC_involutive hI carrierC_ne ((hfix _).mpr hx)

end ActualCarrier
end CurvedDudeney.Gamma
