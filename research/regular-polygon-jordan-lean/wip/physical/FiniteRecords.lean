import CurvedJ3.PhysicalReturn

/-! # There are finitely many whole exterior intervals, without a length measure
Convexity makes every true carrier block either entirely interior or
entirely exterior. The exceptional cut set is already finite; the signs
of its members relative to a state distinguish the remaining components. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set CurvedDudeney Straight Function Coordinates
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

theorem convex_rim_line {X : Set Plane} (hc : Convex ℝ X)
    (f : ℝ →ᵃ[ℝ] Plane) {a b t : ℝ} (hf : f '' Icc a b ⊆ X)
    (ht : t ∈ Ioo a b) (hr : f t ∈ frontier X) : f '' Icc a b ⊆ frontier X := by
  rintro _ ⟨s,hs,rfl⟩
  refine ⟨subset_closure (hf ⟨s,hs,rfl⟩),?_⟩
  intro hsi
  rcases lt_trichotomy s t with h | rfl | h
  · apply hr.2
    apply hc.openSegment_interior_self_subset_interior hsi (hf ⟨b,⟨ht.1.le.trans ht.2.le,le_rfl⟩,rfl⟩)
    rw [← image_openSegment ℝ f,openSegment_eq_Ioo (h.trans ht.2)]
    exact ⟨t,⟨h,ht.2⟩,rfl⟩
  · exact hr.2 hsi
  · apply hr.2
    apply hc.openSegment_self_interior_subset_interior (hf ⟨a,⟨le_rfl,ht.1.le.trans ht.2.le⟩,rfl⟩) hsi
    rw [← image_openSegment ℝ f,openSegment_eq_Ioo (ht.1.trans h)]
    exact ⟨t,⟨ht.1,h⟩,rfl⟩

/-- This includes both endpoints; in particular a selected straight along
the outer rim cannot suddenly become an interior segment. -/
theorem entire_exterior_carrier (d : System D) (u : State d) (he : u ∈ exterior d) :
    (chartOf d u).1.2.2 ⊆ frontier (host X Y u.1.1) := by
  let c := chartOf d u
  let ℓ := (packing d).len c
  have hA : c.axis '' Icc 0 ℓ = c.1.2.2 := (line_image c.ends.1).trans c.ends.2.symm
  have hcont : c.1.2.2 ⊆ host X Y u.1.1 := fun _ hz =>
    (partition D u.1.1).subset_host u.1.2.1 (((partition D u.1.1).closed _).closure_eq.le
      (frontier_subset_closure (c.2.1.2.1 hz)))
  have hx : c.axis (parameter d u) ∈ frontier (host X Y u.1.1) := (parameter_spec d u).2 ▸ he
  exact hA.ge.trans (convex_rim_line (d.convex _) c.axis (hA.le.trans hcont) (parameter_spec d u).1 hx)

theorem block_exterior (d : System D) (u : State d) (he : u ∈ exterior d) :
    (packing d).block (chartOf d u) ⊆ rE d := by
  intro t ht
  obtain ⟨v,rfl,hc,hb,_,_⟩ := encode_on_block d _ t ht
  apply (encode_E d v).mpr
  have h := (carrier_spec d v).2.2.mem
  change v.1.2.2 ∈ (chartOf d v).1.2.2 at h
  rw [hc] at h
  have h' := entire_exterior_carrier d u he h
  change v.1.2.2 ∈ frontier (host X Y v.1.1)
  rw [hb]
  exact h'

def Record (d : System D) := {U : Set ℝ // ∃ x ∈ good d, connectedComponentIn (good d) x = U}

theorem rQ_finite (d : System D) : (rQ d).Finite := by
  have hc : Involutive (realC d) := Conjugacy.lift_involutive _ (encode_injective d) (congruence_involutive d)
  have hs : Involutive (realI d) := Conjugacy.lift_involutive _ (encode_injective d) (seam_involutive d)
  exact Return.exceptional_finite (hs.injective.comp hc.injective) _ (rB_finite d)

def cutSignature (d : System D) (r : ℝ) : ↥(rQ d) → Bool := fun q => decide ((q:ℝ) < r)

theorem same_cut_gap (d : System D) (u v : State d)
    (hu : encode d u ∈ good d) (hv : encode d v ∈ good d)
    (hc : chartOf d u = chartOf d v) (hcut : cutSignature d (encode d u) = cutSignature d (encode d v)) :
    connectedComponentIn (good d) (encode d u) = connectedComponentIn (good d) (encode d v) := by
  let x := encode d u
  let y := encode d v
  let c := chartOf d u
  have hx : x ∈ (packing d).block c := encode_block d u
  have hy : y ∈ (packing d).block c := hc ▸ encode_block d v
  have hb := block_exterior d u ((encode_E d u).mp hu.1)
  have hside (q : ℝ) (hq : q ∈ rQ d) : q < x ↔ q < y := by
    have qh := congrFun hcut ⟨q,hq⟩
    simpa only [cutSignature,decide_eq_decide] using qh
  have sub (s t : ℝ) (hs : s ∈ (packing d).block c) (ht : t ∈ (packing d).block c)
      (hsQ : s ∉ rQ d) (htQ : t ∉ rQ d) (hside' : ∀ q ∈ rQ d, q < s ↔ q < t) :
      Icc s t ⊆ good d := by
    intro z hz
    refine ⟨hb ⟨hs.1.trans_le hz.1,hz.2.trans_lt ht.2⟩,?_⟩
    intro hzQ
    have zt : z < t := lt_of_le_of_ne hz.2 (fun h => htQ (h ▸ hzQ))
    exact (not_lt_of_ge hz.1) ((hside' z hzQ).mpr zt)
  rcases le_total x y with h | h
  · apply connectedComponentIn_eq
    exact (isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr h)
      (sub x y hx hy hu.2 hv.2 hside)) (right_mem_Icc.mpr h)
  · symm
    apply connectedComponentIn_eq
    exact (isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr h)
      (sub y x hy hx hv.2 hu.2 (fun q hq => (hside q hq).symm))) (right_mem_Icc.mpr h)

instance recordsFinite (d : System D) : Finite (Record d) := by
  letI : Finite ↥(rQ d) := rQ_finite d
  have rep (A : Record d) : ∃ v : State d, encode d v ∈ good d ∧
      connectedComponentIn (good d) (encode d v) = A.1 := by
    obtain ⟨r,hr,hcomp⟩ := A.2
    obtain ⟨v,_,rfl⟩ := hr.1
    exact ⟨v,hr,hcomp⟩
  choose v hgood hrec using rep
  let key (A : Record d) := (chartOf d (v A),cutSignature d (encode d (v A)))
  apply Finite.of_injective key
  intro A B h
  exact Subtype.ext ((hrec A).symm.trans ((same_cut_gap d _ _ (hgood A) (hgood B)
    (congrArg Prod.fst h) (congrArg Prod.snd h)).trans (hrec B)))

#print axioms convex_rim_line
#print axioms entire_exterior_carrier
#print axioms recordsFinite
end RegularPolygonJordan.Dynamics
