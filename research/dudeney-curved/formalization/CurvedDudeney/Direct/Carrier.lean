import CurvedDudeney.CoreCertificates
import CurvedDudeney.Direct.Physical

/-!
Intrinsic coordinates on the selected straight carriers. A key records one
owner and one point set. The two placements share the same representative
and therefore the same intrinsic origin, including for reversed motions.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta
open scoped Classical

variable {D : Three} {I : Incidence D} {F : Skeleton I}

def key (a : IntrinsicArc D) := (a.owner, a.arc.carrier)

def keys (F : Skeleton I) := (F.selected.map key).toFinset

abbrev Key (F : Skeleton I) := ↥(keys F)
abbrev Occ (F : Skeleton I) := Label (Key F)

theorem represents (k : Key F) : ∃ a ∈ F.selected, key a = k.val :=
  List.mem_map.mp (List.mem_toFinset.mp k.property)

def rep (k : Key F) : IntrinsicArc D := (represents k).choose

theorem rep_mem (k : Key F) : rep k ∈ F.selected := (represents k).choose_spec.1

theorem key_rep (k : Key F) : key (rep k) = k.val := (represents k).choose_spec.2

theorem rep_unique {k l : Key F} (h : SameArc (rep k) (rep l)) : k = l := by
  apply Subtype.ext
  rw [← key_rep k, ← key_rep l]
  exact Prod.ext h.1 h.2

theorem selected_key {a : IntrinsicArc D} (ha : a ∈ F.selected) :
    ∃ k : Key F, SameArc (rep k) a := by
  let k : Key F := ⟨key a, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, ha, rfl⟩)⟩
  exact ⟨k, congrArg Prod.fst (key_rep k), congrArg Prod.snd (key_rep k)⟩

def len (k : Key F) := dist (rep k).arc.start (rep k).arc.finish

theorem pos (k : Key F) : 0 < len k := by
  apply dist_pos.mpr
  intro h
  have e := (rep k).arc.injective h
  exact zero_ne_one (α := ℝ) (congrArg Subtype.val e)

def raw (k : Key F) : ℝ →ᵃ[ℝ] Plane :=
  (AffineMap.lineMap (rep k).arc.start (rep k).arc.finish).comp
    (((len k)⁻¹ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap)

theorem raw_apply (k : Key F) (t : ℝ) :
    raw k t = AffineMap.lineMap (rep k).arc.start (rep k).arc.finish (t / len k) := by
  rw [div_eq_mul_inv, mul_comm]
  rfl

theorem raw_dist (k : Key F) (t u : ℝ) : dist (raw k t) (raw k u) = |t - u| := by
  rw [raw_apply, raw_apply, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
    dist_eq_norm, add_sub_add_right_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
    ← sub_div, abs_div, abs_of_pos (pos k), ← dist_eq_norm, dist_comm]
  exact div_mul_cancel₀ _ (pos k).ne'

theorem interval_image (f : ℝ →ᵃ[ℝ] Plane) {s t : ℝ} (h : s ≤ t) :
    f '' Icc s t = segment ℝ (f s) (f t) := by
  rw [← segment_eq_Icc h, image_segment]

theorem raw_image (k : Key F) : raw k '' Icc 0 (len k) = (rep k).arc.carrier := by
  rw [interval_image _ (pos k).le, F.straight _ (rep_mem k)]
  simp [raw_apply, (pos k).ne']

def phase (a : Occ F) := phaseOfBit a.1
def owner (a : Occ F) := (rep a.2).owner
def motion (a : Occ F) := placementMotion D (phase a) (owner a)

def chart (a : Occ F) : ℝ →ᵃ[ℝ] Plane :=
  (motion a).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.comp (raw a.2)

theorem chart_apply (a : Occ F) (t : ℝ) : chart a t = motion a (raw a.2 t) := rfl

theorem chart_dist (a : Occ F) (t u : ℝ) : dist (chart a t) (chart a u) = |t - u| := by
  rw [chart_apply, chart_apply, (motion a).dist_eq, raw_dist]

theorem chart_inj (a : Occ F) : Function.Injective (chart a) := by
  intro s t e
  have h := chart_dist a s t
  rw [e, dist_self] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp h.symm)

theorem chart_cont (a : Occ F) : Continuous (chart a) :=
  (show Isometry (chart a) from Isometry.of_dist_eq fun t u =>
    (chart_dist a t u).trans (Real.dist_eq t u).symm).continuous

def closedBand (a : Occ F) := chart a '' Icc 0 (len a.2)

theorem band_eq (a : Occ F) : closedBand a = motion a '' (rep a.2).arc.carrier := by
  rw [← raw_image, image_image]
  rfl

theorem band_physical (a : Occ F) :
    closedBand a = arcPhysical (phase a) (rep a.2) := by
  rw [band_eq]
  unfold motion owner placementMotion arcPhysical
  cases phase a
  · exact Set.image_id _
  · rfl

theorem boundary_iff (c : Placement) (i : Fin 3) (x : Plane) :
    placementMotion D c i x ∈ frontier (D.placed c i) ↔ x ∈ frontier (D.pieces i) := by
  cases c with
  | source => rfl
  | target =>
    change D.motion i x ∈ frontier (D.motion i '' D.pieces i) ↔ _
    have eq : D.motion i '' frontier (D.pieces i) = frontier (D.motion i '' D.pieces i) :=
      (D.motion i).toHomeomorph.image_frontier _
    rw [← eq]
    exact (D.motion i).injective.mem_set_image

theorem band_boundary (a : Occ F) :
    closedBand a ⊆ frontier (D.placed (phase a) (owner a)) := by
  rw [band_eq]
  rintro _ ⟨p, hp, rfl⟩
  exact (boundary_iff _ _ _).mpr ((rep a.2).boundary hp)

def layout (F : Skeleton I) : Physical (Key F) Plane where
  length := len
  positive := pos
  line a := chart a
  metric := chart_dist
  outer := Finset.univ.filter fun a => closedBand a ⊆ frontier (outerRegion (phase a))

theorem outer_iff (a : Occ F) : a ∈ (layout F).outer ↔
    closedBand a ⊆ frontier (outerRegion (phase a)) := by simp [layout]

abbrev Pt (F : Skeleton I) := (layout F).lines.Point

def loc (x : Pt F) := chart x.label x.pos

theorem loc_mem (x : Pt F) : loc x ∈ closedBand x.label :=
  ⟨x.pos, Ioo_subset_Icc_self x.interior, rfl⟩

theorem loc_owner (x : Pt F) : owner x.label ∈ actualOwners D (phase x.label) (loc x) :=
  (mem_actualOwners _ _ _ _).mpr (band_boundary _ (loc_mem x))

end CurvedDudeney.Direct.Carrier
