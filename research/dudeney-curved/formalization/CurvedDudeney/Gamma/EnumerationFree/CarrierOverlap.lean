import CurvedDudeney.Gamma.EnumerationFree.PassPaths
import CurvedDudeney.Eta.EnumerationFree.Terminal

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Gamma
open EnumerationFree Set
open scoped Classical

section Carrier
variable {D : Three} {J : Incidence D} {F : Skeleton J} {W : WholeArcPartition F}

def carrierIntrinsic (x : CarrierState W) : IntrinsicPoint D :=
  ⟨(W.arc x.carrier).owner, x.point, (W.arc x.carrier).boundary x.interiorPoint.1⟩

theorem carrierIntrinsic_physical (x : CarrierState W) :
    physical x.placement (carrierIntrinsic x) = x.placed :=
  Beta.physical_eq_motion _ _

theorem carrier_owner_mem (G : IncidenceGeometry J) (x : CarrierState W) :
    (W.arc x.carrier).owner ∈ actualOwners D x.placement x.placed := by
  have h := G.actualBoundary x.placement (carrierIntrinsic x)
  rw [carrierIntrinsic_physical] at h
  exact h

/-- The owner and intrinsic point determine a unique open selected interval. -/
theorem carrierState_intrinsic_ext (x y : CarrierState W)
    (hc : x.placement = y.placement)
    (ho : (W.arc x.carrier).owner = (W.arc y.carrier).owner)
    (hp : x.point = y.point) : x = y := by
  have hj : x.carrier = y.carrier := by
    by_contra hn
    exact (Set.disjoint_left.mp (W.disjointInterior _ _ hn ho))
      x.interiorPoint (hp.symm ▸ y.interiorPoint.1)
  rcases x with ⟨c,i,p,hs,hi⟩
  rcases y with ⟨d,j,q,ht,hj'⟩
  dsimp at hc hj hp
  subst d
  subst j
  subst q
  rfl

theorem carrierState_physical_ext (x y : CarrierState W)
    (hc : x.placement = y.placement)
    (ho : (W.arc x.carrier).owner = (W.arc y.carrier).owner)
    (hp : x.placed = y.placed) : x = y := by
  apply carrierState_intrinsic_ext x y hc ho
  apply (Beta.placementMotion D x.placement (W.arc x.carrier).owner).injective
  simpa only [CarrierState.placed,← hc,← ho] using hp

def carrierRegular (x : CarrierState W) : Prop :=
  ¬ carrierPass x ∧ ¬ carrierExterior x

theorem carrier_regular_owner_bound (G : IncidenceGeometry J) (x : CarrierState W)
    (hr : carrierRegular x) : (actualOwners D x.placement x.placed).card ≤ 2 := by
  have hm := carrier_owner_mem G x
  have hP := Alpha.frontierPlacedSubset D x.placement (W.arc x.carrier).owner
    ((mem_actualOwners D x.placement x.placed _).mp hm)
  have hx := Alpha.placedSubset D x.placement (W.arc x.carrier).owner hP
  have hi : x.placed ∈ interior (outerRegion x.placement) := by
    by_contra hn
    exact hr.2 ⟨subset_closure hx,hn⟩
  have hu := Alpha.owners_card_le_three D x.placement x.placed
  by_contra hn
  exact hr.1 ⟨hi,le_antisymm hu (by omega)⟩

/-- Regularity is invariant under physical overlap. -/
theorem carrierRegular_of_overlap {x y : CarrierState W}
    (h : carrierOverlap x y) (hr : carrierRegular x) : carrierRegular y := by
  unfold carrierRegular carrierPass carrierExterior at hr ⊢
  rw [← h.1,← h.2.2]
  exact hr

/-- The overlap relation is single-valued at every regular point.
No finiteness of the continuous state space is used. -/
theorem carrierOverlap_unique (G : IncidenceGeometry J) {x y z : CarrierState W}
    (hr : carrierRegular x) (hy : carrierOverlap x y) (hz : carrierOverlap x z) : y=z := by
  have hx := carrier_owner_mem G x
  have hY : (W.arc y.carrier).owner ∈ actualOwners D x.placement x.placed := by
    rw [hy.1,hy.2.2]
    exact carrier_owner_mem G y
  have hZ : (W.arc z.carrier).owner ∈ actualOwners D x.placement x.placed := by
    rw [hz.1,hz.2.2]
    exact carrier_owner_mem G z
  have ho : (W.arc y.carrier).owner = (W.arc z.carrier).owner := by
    by_contra hn
    have hsub : ({(W.arc x.carrier).owner,(W.arc y.carrier).owner,
        (W.arc z.carrier).owner} : Finset (Fin 3)) ⊆ actualOwners D x.placement x.placed := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact hx
      · exact hY
      · exact hZ
    have h := Finset.card_le_card hsub
    have hcard : ({(W.arc x.carrier).owner,(W.arc y.carrier).owner,
        (W.arc z.carrier).owner} : Finset (Fin 3)).card = 3 := by
      simp [hy.2.1,hz.2.1,hn]
    rw [hcard] at h
    have hb := carrier_regular_owner_bound G x hr
    omega
  exact carrierState_physical_ext y z (hy.1.symm.trans hz.1) ho (hy.2.2.symm.trans hz.2.2)

/-- Choice is used only after geometric existence; at a terminal state
the map is the identity. -/
def carrierIOf (hex : ∀ x : CarrierState W, carrierRegular x → ∃ y, carrierOverlap x y)
    (x : CarrierState W) : CarrierState W :=
  if h : carrierRegular x then Classical.choose (hex x h) else x

theorem carrierIOf_overlap
    (hex : ∀ x : CarrierState W, carrierRegular x → ∃ y, carrierOverlap x y)
    (x : CarrierState W) (hr : carrierRegular x) : carrierOverlap x (carrierIOf hex x) := by
  rw [carrierIOf,dif_pos hr]
  exact Classical.choose_spec (hex x hr)

theorem carrierIOf_fixed
    (hex : ∀ x : CarrierState W, carrierRegular x → ∃ y, carrierOverlap x y)
    (x : CarrierState W) : carrierIOf hex x = x ↔ carrierPass x ∨ carrierExterior x := by
  classical
  by_cases hr : carrierRegular x
  · have ho := carrierIOf_overlap hex x hr
    constructor
    · intro he
      exact (ho.2.1 (congrArg (fun y : CarrierState W => (W.arc y.carrier).owner) he.symm)).elim
    · intro ht
      exact (ht.elim hr.1 hr.2).elim
  · rw [carrierIOf,dif_neg hr]
    unfold carrierRegular at hr
    tauto

theorem carrierIOf_involutive (G : IncidenceGeometry J)
    (hex : ∀ x : CarrierState W, carrierRegular x → ∃ y, carrierOverlap x y) :
    Function.Involutive (carrierIOf hex) := by
  intro x
  by_cases hr : carrierRegular x
  · have ho := carrierIOf_overlap hex x hr
    have hrev := carrierOverlap_symm ho
    have hy := carrierRegular_of_overlap ho hr
    exact carrierOverlap_unique G hy (carrierIOf_overlap hex _ hy) hrev
  · have h : carrierIOf hex x = x := by rw [carrierIOf,dif_neg hr]
    simp only [h]

/-- Only exclusion of overlap at terminal states is additionally needed
to identify every physical overlap with a nontrivial involution edge. -/
theorem carrierIOf_exact (G : IncidenceGeometry J)
    (hex : ∀ x : CarrierState W, carrierRegular x → ∃ y, carrierOverlap x y)
    (hterminal : ∀ x y : CarrierState W, carrierOverlap x y → carrierRegular x)
    (x y : CarrierState W) : carrierOverlap x y ↔ carrierIOf hex x = y ∧ x ≠ y := by
  constructor
  · intro ho
    refine ⟨carrierOverlap_unique G (hterminal _ _ ho) (carrierIOf_overlap hex _ (hterminal _ _ ho)) ho,?_⟩
    intro h
    exact ho.2.1 (congrArg (fun z : CarrierState W => (W.arc z.carrier).owner) h)
  · rintro ⟨rfl,hn⟩
    by_cases hr : carrierRegular x
    · exact carrierIOf_overlap hex x hr
    · exact (hn (by rw [carrierIOf,dif_neg hr])).elim

end Carrier
end CurvedDudeney.Gamma
