import CurvedDudeney.Direct.CylinderPoints
import CurvedDudeney.Direct.ReturnTrace
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Data.Fintype.Sigma

/-!
Choose the closed middle half of each representative window. At each
step before the first return it gives one strip in the corresponding
owner cylinder. We record the base of each full-height strip.
-/
set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta
open scoped Classical
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  (J : IncidenceGeometry I) (S : SkeletonCertificate F)
  {G : Finset (Band (Occ F))} (P : (system J S).straight.Pairing G)

abbrev StripIndex := Σ a : ↥P.representatives, Fin (P.legs a.val).time

def stripBase (j : StripIndex J S P) : Set (Fin 3 × Plane) :=
  let a := j.1.val
  {p | ∃ t : Window a.val.rad, t.val ∈ Icc (-(a.val.rad/2)) (a.val.rad/2) ∧
    base ((P.legs a).visit j.2.val t) = p}

def removed := ⋃ j : StripIndex J S P, stripBase J S P j

theorem strips_disjoint
    (cover : Band.Cover ((system J S).straight.points (system J S).matching.regular) G) :
    Pairwise (fun j k => Disjoint (stripBase J S P j) (stripBase J S P k)) := by
  rintro ⟨⟨a, ha⟩, i⟩ ⟨⟨b, hb⟩, j⟩ ne
  apply Set.disjoint_left.mpr
  rintro p ⟨s, _, es⟩ ⟨t, _, et⟩
  have fa : P.first a := (Finset.mem_filter.mp ha).2
  have fb : P.first b := (Finset.mem_filter.mp hb).2
  obtain ⟨ab, ij, _⟩ := P.visit_unique cover fa fb i.isLt j.isLt s t
    (base_eq J S (es.trans et.symm))
  subst b
  have same : i = j := Fin.ext ij
  subst j
  exact ne rfl

theorem strip_segment
    (cover : Band.Cover ((system J S).straight.points (system J S).matching.regular) G)
    (j : StripIndex J S P) :
    ∃ (i : Fin 3) (x y : Plane), dist x y = j.1.val.val.rad ∧
      stripBase J S P j = Prod.mk i '' segment ℝ x y ∧
      segment ℝ x y ⊆ frontier (D.pieces i) := by
  let a := j.1.val
  let L := P.legs a
  let r := a.val.rad
  have hr : 0 < r := (cover.gaps _ a.property).radius
  obtain ⟨b, v, track⟩ := L.wide hr j.2.val
  let f (t : ℝ) := raw b.2 (v.eval t)
  have iso : Isometry f := by
    apply Isometry.of_dist_eq
    intro s t
    unfold f
    rw [raw_dist, ← Real.dist_eq, (motion_iso v).dist_eq]
  let l := iso.affineIsometryOfStrictConvexSpace.toAffineMap
  have shape (t : Window r) : base (L.visit j.2.val t) = (owner b, f t) := by
    obtain ⟨lab, val⟩ : (L.visit j.2.val t).label = b ∧ (L.visit j.2.val t).pos = v.eval t :=
      track t
    unfold base baseAt
    rw [lab, val]
  have sub : Icc (-(r/2)) (r/2) ⊆ Ioo (-r) r := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have interval : f '' Icc (-(r/2)) (r/2) = segment ℝ (f (-(r/2))) (f (r/2)) :=
    interval_image l (neg_le_self (half_pos hr).le)
  refine ⟨owner b, f (-(r/2)), f (r/2), ?_, ?_, ?_⟩
  · change dist (f (-(r/2))) (f (r/2)) = r
    rw [iso.dist_eq, Real.dist_eq, abs_of_neg (by linarith : -(r/2) - r/2 < 0)]
    ring
  · rw [← interval]
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨f t, ⟨t, ht, rfl⟩, (shape t).symm⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨⟨t, sub ht⟩, ht, shape ⟨t, sub ht⟩⟩
  · rw [← interval]
    rintro _ ⟨t, ht, rfl⟩
    let w : Window r := ⟨t, sub ht⟩
    have bd := base_boundary (L.visit j.2.val w)
    rw [shape] at bd
    exact bd

theorem removed_compact
    (cover : Band.Cover ((system J S).straight.points (system J S).matching.regular) G) :
    IsCompact (removed J S P) := by
  apply isCompact_iUnion
  intro j
  obtain ⟨i, x, y, _, shape, _⟩ := strip_segment J S P cover j
  rw [shape, segment_eq_image_lineMap]
  exact (isCompact_Icc.image AffineMap.lineMap_continuous).image
    (continuous_const.prodMk continuous_id)

theorem removed_regular {p : Fin 3 × Plane} (hp : p ∈ removed J S P) :
    ∃ x : Pt F, (system J S).matching.onReturn x ∧ base x = p := by
  obtain ⟨j, t, _, eq⟩ := mem_iUnion.mp hp
  exact ⟨_, (P.legs j.1.val).used t j.2.val, eq⟩

theorem removed_unmarked {p : Fin 3 × Plane} (hp : p ∈ removed J S P) :
    ∀ c, p.2 ∉ I.marks c p.1 := by
  obtain ⟨_, ret, rfl⟩ := removed_regular J S P hp
  exact return_unmarked (J := J) (S := S) ret

theorem kept_avoids_strips {a : Occ F} {t : ℝ} (h : kept J S a t) :
    baseAt a t ∉ removed J S P := by
  intro hp
  obtain ⟨_, ret, eq⟩ := removed_regular J S P hp
  exact return_avoids_kept (J := J) (S := S) ret h eq

end CurvedDudeney.Direct.Carrier
