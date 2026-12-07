import CurvedDudeney.Alpha.FlagCycle

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set

/-- Actual local inside labels distinguish the two crosscut cells:
they cannot both agree with the same regular closed piece near its
boundary point. -/
theorem actualSideAt_unique {K A B P : Set Plane} {x : Plane}
    (hK : IsClosed K) (hreg : closure (interior K) = K)
    (hx : x ∈ frontier K)
    (hd : Disjoint (Schoenflies.inside (A ∪ P)) (Schoenflies.inside (B ∪ P)))
    (ha : ActualSideAt K A P x) (hb : ActualSideAt K B P x) : False := by
  obtain ⟨r,hr,ha⟩ := ha
  obtain ⟨s,hs,hb⟩ := hb
  have hx' : x ∈ closure (interior K) := by
    rw [hreg]
    exact hK.closure_eq.le (frontier_subset_closure hx)
  obtain ⟨z,hz,hzd⟩ := Metric.mem_closure_iff.mp hx' (min r s) (lt_min hr hs)
  have hzb : z ∈ Metric.ball x (min r s) :=
    Metric.mem_ball.mpr (by rwa [dist_comm])
  exact disjoint_left.mp hd
    (ha.le ⟨hz,Metric.ball_subset_ball (min_le_left _ _) hzb⟩).1
    (hb.le ⟨hz,Metric.ball_subset_ball (min_le_right _ _) hzb⟩).1

/-- Cyclic CCW betweenness uses three actual displacement determinants,
so it applies to both the short and long circle arcs. -/
def ExitCCWBetween (x p z q : Plane) : Prop :=
  (0 < exitDet x p z ∧ 0 < exitDet x z q) ∨
  (0 < exitDet x z q ∧ 0 < exitDet x q p) ∨
  (0 < exitDet x q p ∧ 0 < exitDet x p z)

def exitCCWArc (x : Plane) (r : ℝ) (p q : Plane) : Set Plane :=
  {p,q} ∪ {z | z ∈ Metric.sphere x r ∧ ExitCCWBetween x p z q}

theorem exitCCWBetween_motion_positive (g : Plane ≃ᵢ Plane) (hg : motionDet g = 1)
    (x p z q : Plane) :
    ExitCCWBetween (g x) (g p) (g z) (g q) ↔ ExitCCWBetween x p z q := by
  simp only [ExitCCWBetween,motion_exitDet,hg,one_mul]

theorem exitCCWBetween_motion_negative (g : Plane ≃ᵢ Plane) (hg : motionDet g = -1)
    (x p z q : Plane) :
    ExitCCWBetween (g x) (g q) (g z) (g p) ↔ ExitCCWBetween x p z q := by
  simp only [ExitCCWBetween,motion_reversed_exitDet,hg,neg_neg,one_mul]
  tauto

theorem exitCCWArc_motion_positive (g : Plane ≃ᵢ Plane) (hg : motionDet g = 1)
    (x p q : Plane) (r : ℝ) :
    g '' exitCCWArc x r p q = exitCCWArc (g x) r (g p) (g q) := by
  ext z
  obtain ⟨y,rfl⟩ := g.surjective z
  have hm : g y ∈ g '' exitCCWArc x r p q ↔ y ∈ exitCCWArc x r p q := by
    constructor
    · rintro ⟨w,hw,he⟩
      exact (g.injective he) ▸ hw
    · intro h
      exact mem_image_of_mem g h
  rw [hm]
  simp only [exitCCWArc,mem_union,mem_insert_iff,mem_singleton_iff,mem_setOf_eq,
    Metric.mem_sphere,g.injective.eq_iff,g.isometry.dist_eq,exitCCWBetween_motion_positive g hg]

theorem exitCCWArc_motion_negative (g : Plane ≃ᵢ Plane) (hg : motionDet g = -1)
    (x p q : Plane) (r : ℝ) :
    g '' exitCCWArc x r p q = exitCCWArc (g x) r (g q) (g p) := by
  ext z
  obtain ⟨y,rfl⟩ := g.surjective z
  have hm : g y ∈ g '' exitCCWArc x r p q ↔ y ∈ exitCCWArc x r p q := by
    constructor
    · rintro ⟨w,hw,he⟩
      exact (g.injective he) ▸ hw
    · intro h
      exact mem_image_of_mem g h
  rw [hm]
  simp only [exitCCWArc,mem_union,mem_insert_iff,mem_singleton_iff,mem_setOf_eq,
    Metric.mem_sphere,g.injective.eq_iff,g.isometry.dist_eq,exitCCWBetween_motion_negative g hg]
  tauto

/-- Additive orientation witness: the positive CCW interval must agree
with the actual Jordan interior on an ambient neighborhood. This is
stronger than the trigonometric equations alone. P is supplied by the
actual first-exit crosscut. -/
structure PositiveExitSector (K P : Set Plane) (x p q : Plane) (r : ℝ) where
  radius_pos : 0 < r
  leftOn : p ∈ Metric.sphere x r
  rightOn : q ∈ Metric.sphere x r
  distinct : p ≠ q
  angle : ℝ
  positive : 0 < angle
  lessFull : angle < 2 * Real.pi
  cosine : exitDot x p q = r^2 * Real.cos angle
  sine : exitDet x p q = r^2 * Real.sin angle
  actual : ActualSideAt K (exitCCWArc x r p q) P x

/-- A positive isometry transports a genuinely selected angle
without changing its value or order. -/
def PositiveExitSector.motionPositive {K P : Set Plane} {x p q : Plane} {r : ℝ}
    (S : PositiveExitSector K P x p q r) (g : Plane ≃ᵢ Plane) (hg : motionDet g = 1) :
    PositiveExitSector (g '' K) (g '' P) (g x) (g p) (g q) r where
  radius_pos := S.radius_pos
  leftOn := Metric.mem_sphere.mpr (by rw [g.isometry.dist_eq]; exact Metric.mem_sphere.mp S.leftOn)
  rightOn := Metric.mem_sphere.mpr (by rw [g.isometry.dist_eq]; exact Metric.mem_sphere.mp S.rightOn)
  distinct := fun h => S.distinct (g.injective h)
  angle := S.angle
  positive := S.positive
  lessFull := S.lessFull
  cosine := by rw [motion_exitDot]; exact S.cosine
  sine := by rw [motion_exitDet,hg,one_mul]; exact S.sine
  actual := by
    have h := actualSideAt_motion g S.actual
    rwa [exitCCWArc_motion_positive g hg] at h

/-- Reflection reverses the exit order but preserves the true interior
side certificate and the numerical angle. -/
def PositiveExitSector.motionNegative {K P : Set Plane} {x p q : Plane} {r : ℝ}
    (S : PositiveExitSector K P x p q r) (g : Plane ≃ᵢ Plane) (hg : motionDet g = -1) :
    PositiveExitSector (g '' K) (g '' P) (g x) (g q) (g p) r where
  radius_pos := S.radius_pos
  leftOn := Metric.mem_sphere.mpr (by rw [g.isometry.dist_eq]; exact Metric.mem_sphere.mp S.rightOn)
  rightOn := Metric.mem_sphere.mpr (by rw [g.isometry.dist_eq]; exact Metric.mem_sphere.mp S.leftOn)
  distinct := fun h => S.distinct (g.injective h).symm
  angle := S.angle
  positive := S.positive
  lessFull := S.lessFull
  cosine := by
    rw [motion_exitDot]
    have hd : exitDot x q p = exitDot x p q := by unfold exitDot; ring
    rw [hd]
    exact S.cosine
  sine := by rw [motion_reversed_exitDet,hg,neg_neg,one_mul]; exact S.sine
  actual := by
    have h := actualSideAt_motion g S.actual
    rwa [exitCCWArc_motion_negative g hg] at h

theorem PositiveExitSector.motionPositive_angle {K P : Set Plane} {x p q : Plane} {r : ℝ}
    (S : PositiveExitSector K P x p q r) (g : Plane ≃ᵢ Plane) (hg : motionDet g = 1) :
    (S.motionPositive g hg).angle = S.angle := rfl

theorem PositiveExitSector.motionNegative_angle {K P : Set Plane} {x p q : Plane} {r : ℝ}
    (S : PositiveExitSector K P x p q r) (g : Plane ≃ᵢ Plane) (hg : motionDet g = -1) :
    (S.motionNegative g hg).angle = S.angle := rfl

end CurvedDudeney.Alpha
