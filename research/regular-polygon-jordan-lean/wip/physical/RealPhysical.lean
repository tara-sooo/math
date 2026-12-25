import CurvedJ3.PhysicalCoordinates
import CurvedJ3.StepLocal
import CurvedJ3.Conjugacy

/-! # The analytic atlas arises from each genuine two-placement dissection
The only coordinate choices are orientations of finite nondegenerate
segments. All local metric and terminal assumptions are proved from the
genuine charts, owners and pointwise original motions. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set CurvedDudeney Straight Function Coordinates Conjugacy
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

def realC (d : System D) := lift (encode d) (congruence d)
def realI (d : System D) := lift (encode d) (seam d)
def realF (d : System D) := realI d ∘ realC d
def rE (d : System D) := encode d '' exterior d
def rB (d : System D) := encode d '' singular d
def rQ (d : System D) := Return.exceptional (realF d) (rE d) (rB d)
def good (d : System D) := rE d \ rQ d

theorem realF_encode (d : System D) (u : State d) :
    realF d (encode d u) = encode d (F d u) := by
  simp only [realF,comp_apply,realC,realI,lift_at _ (encode_injective d),F]
theorem encode_E (d : System D) (u : State d) : encode d u ∈ rE d ↔ u ∈ exterior d :=
  Conjugacy.mem_image _ (encode_injective d) _ _
theorem encode_B (d : System D) (u : State d) : encode d u ∈ rB d ↔ u ∈ singular d :=
  Conjugacy.mem_image _ (encode_injective d) _ _

theorem rB_finite (d : System D) : (rB d).Finite := by
  have hf : (singular d).Finite := Finite.of_injective _ (charge d).injective
  exact hf.image _
theorem exterior_singular_disjoint (d : System D) : Disjoint (rE d) (rB d) := by
  apply disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ hB
  exact disjoint_left.mp (terminal_disjoint d) hu ((encode_B d u).mp hB)

theorem local_real_coordinates (d : System D) (u : State d) (V : Set Plane)
    (hV : IsOpen V) (hx : u.1.2.2 ∈ V) :
    ∃ U : Set ℝ, IsOpen U ∧ encode d u ∈ U ∧ ∀ r ∈ U, ∃ v : State d,
      encode d v = r ∧ chartOf d v = chartOf d u ∧ v.1.1 = u.1.1 ∧ v.1.2.1 = u.1.2.1 ∧ v.1.2.2 ∈ V := by
  let c := chartOf d u
  let G := fun r : ℝ => c.axis (r-(packing d).off c)
  have hG : Continuous G := c.unitSpeed.continuous.comp (continuous_id.sub continuous_const)
  have eval : G (encode d u) = u.1.2.2 := by
    change c.axis (((packing d).off c + parameter d u) - (packing d).off c) = _
    rw [add_sub_cancel_left]
    exact (parameter_spec d u).2
  refine ⟨(packing d).block c ∩ G ⁻¹' V,((packing d).block_open c).inter (hV.preimage hG),
    ⟨encode_block d u,eval ▸ hx⟩,?_⟩
  intro r hr
  obtain ⟨v,hv,hc,hb,hi,hy⟩ := encode_on_block d c r hr.1
  exact ⟨v,hv,hc,hb,hi,hy ▸ hr.2⟩

theorem rE_open (d : System D) : IsOpen (rE d) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨u,hE,rfl⟩
  have hn : u ∉ singular d := fun hh => disjoint_left.mp (terminal_disjoint d) hE hh
  obtain ⟨V,hV,hx,H⟩ := local_seam d u.1.1 u.1.2.1 u.1.2.2 u.2 hn
  obtain ⟨U,hU,hr,hs⟩ := local_real_coordinates d u V hV hx
  refine ⟨U,?_,hU,hr⟩
  intro r hr
  obtain ⟨v,rfl,_,hb,hi,hsp⟩ := hs r hr
  apply (encode_E d v).mpr
  obtain ⟨⟨a,i,x⟩,sx⟩ := u
  obtain ⟨⟨b,j,y⟩,sy⟩ := v
  change b = a at hb
  change j = i at hi
  subst b; subst j
  exact (H y sy hsp).2.1.mpr hE

theorem localDistance_actual (d : System D) :
    Return.LocalDistance (realF d) (packing d).space (rE d) (rB d) := by
  intro x hx hn
  obtain ⟨u,rfl⟩ := (encode_range d).ge hx
  rw [realF_encode] at hn
  obtain ⟨V,hV,hxV,hstep⟩ := actual_step_local d u (fun hh => hn ((encode_B d _).mpr hh))
  obtain ⟨U,hU,hr,hcoord⟩ := local_real_coordinates d u V hV hxV
  have rows (r : ℝ) (hr : r ∈ U) : ∃ v : State d, encode d v = r ∧ chartOf d v = chartOf d u ∧
      v.1.1 = u.1.1 ∧ v.1.2.1 = u.1.2.1 ∧ chartOf d (F d v) = chartOf d (F d u) ∧
      (F d v ∈ exterior d ↔ F d u ∈ exterior d) := by
    obtain ⟨v,he,hc,hb,hi,hy⟩ := hcoord r hr
    obtain ⟨hc',hr'⟩ := hstep v hb hi hy
    exact ⟨v,he,hc,hb,hi,hc',hr'⟩
  refine ⟨U,hU,hr,?_,?_⟩
  · intro r hr s hs
    obtain ⟨v,rfl,hc,hb,hi,hc',_⟩ := rows r hr
    obtain ⟨w,rfl,hcw,hbw,hiw,hcw',_⟩ := rows s hs
    rw [realF_encode,realF_encode,encode_dist d (hc'.trans hcw'.symm),encode_dist d (hc.trans hcw.symm),
      F_spatial_dist d (hb.trans hbw.symm) (hi.trans hiw.symm)]
  · by_cases ht : F d u ∈ exterior d
    · left; intro s hs
      obtain ⟨v,rfl,_,_,_,_,hh⟩ := rows s hs
      exact (realF_encode d v).symm ▸ (encode_E d _).mpr (hh.mpr ht)
    · right; intro s hs
      obtain ⟨v,rfl,_,_,_,_,hh⟩ := rows s hs
      rw [realF_encode,encode_E]
      exact ht ∘ hh.mp

def actualAtlas (d : System D) :
    Return.Atlas (realF d) (packing d).space (rE d) (rB d) ((ℝ ≃ᵢ ℝ) × Bool) :=
  Return.atlasOfLocalDistance (localDistance_actual d)

theorem actual_component_pairing (d : System D) {x : ℝ} (hx : x ∈ good d) :
    let W := good d
    let U := connectedComponentIn W x
    ∃ n : ℕ, ∃ g : ℝ ≃ᵢ ℝ, (∀ z ∈ U, Reversal.First (realF d) (rE d) (rB d) n z (g z)) ∧
      g '' U = connectedComponentIn W (g x) ∧ U ≠ connectedComponentIn W (g x) := by
  let S := (packing d).space
  have cI : Involutive (realC d) := lift_involutive _ (encode_injective d) (congruence_involutive d)
  have sI : Involutive (realI d) := lift_involutive _ (encode_injective d) (seam_involutive d)
  have free (r : ℝ) (hr : r ∈ S) : realC d r ≠ r := by
    obtain ⟨v,rfl⟩ := (encode_range d).ge hr
    exact fun h => congruence_no_fixed d v ((encode_injective d) ((lift_at _ (encode_injective d) _ _).symm.trans h))
  have fixE (r : ℝ) (hr : r ∈ rE d) : realI d r = r := by
    obtain ⟨v,hv,rfl⟩ := hr
    rw [realI,lift_at _ (encode_injective d), (fixed_iff_terminal d v).mpr (Or.inl hv)]
  have fixB (r : ℝ) (hr : r ∈ rB d) : realI d r = r := by
    obtain ⟨v,hv,rfl⟩ := hr
    rw [realI,lift_at _ (encode_injective d), (fixed_iff_terminal d v).mpr (Or.inr hv)]
  have fixed (r : ℝ) (hr : r ∈ S) (h : realI d r = r) : r ∈ rE d ∪ rB d := by
    obtain ⟨v,rfl⟩ := (encode_range d).ge hr
    rw [realI,lift_at _ (encode_injective d)] at h
    rcases (fixed_iff_terminal d v).mp ((encode_injective d) h) with he | hb
    · exact Or.inl ((encode_E d v).mpr he)
    · exact Or.inr ((encode_B d v).mpr hb)
  have interiorS : rE d ⊆ S := by
    rintro _ ⟨v,_,rfl⟩
    exact (encode_range d).le ⟨v,rfl⟩
  have maps : MapsTo (realF d) S S := by
    intro r hr
    obtain ⟨v,rfl⟩ := (encode_range d).ge hr
    exact (realF_encode d v).symm ▸ (encode_range d).le ⟨F d v,rfl⟩
  obtain ⟨K,hK,hSK⟩ := (packing d).compact_enclosure
  exact Return.component_pairing cI sI free fixE fixB fixed (rE_open d)
    (exterior_singular_disjoint d) (rB_finite d) interiorS hSK hK maps (actualAtlas d) hx

#print axioms rE_open
#print axioms actualAtlas
#print axioms actual_component_pairing
end RegularPolygonJordan.Dynamics
