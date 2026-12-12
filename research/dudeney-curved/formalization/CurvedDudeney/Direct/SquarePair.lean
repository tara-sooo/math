import CurvedDudeney.Direct.CornerBands
import CurvedDudeney.Direct.FlagTransport

/-!
The exceptional square pairing. The mate cannot be on the triangle:
one of its ends would identify a triangle tip with a square tip. Among
square bands of the right length the two occupied sides are excluded.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta DiskCount
variable {D : Three} {I : Incidence D} {F : Skeleton I} {J : IncidenceGeometry I}
  {S : SkeletonCertificate F} {a b : Occ F} {i j : Fin 4}

def BlockedPair (J : IncidenceGeometry I) :=
  (Blocked J 0 ∧ Blocked J 1) ∨ (Blocked J 2 ∧ Blocked J 3)

theorem blocked_pair {x y : Plane}
    (sites : (↑(J.junctions .target) : Set Plane) = {x,y})
    (nx : ¬ OuterCorner .target x) (ny : ¬ OuterCorner .target y)
    (across : (x 1 = 0 ∧ y 1 = equalAreaSide) ∨ (y 1 = 0 ∧ x 1 = equalAreaSide) ∨
      (x 0 = 0 ∧ y 0 = equalAreaSide) ∨ (y 0 = 0 ∧ x 0 = equalAreaSide)) :
    BlockedPair J := by
  have one (p : Plane) (hp : p ∈ J.junctions .target) (np : ¬ OuterCorner .target p) :
      (p 1 = 0 → Blocked J 0) ∧ (p 1 = equalAreaSide → Blocked J 1) ∧
      (p 0 = 0 → Blocked J 2) ∧ (p 0 = equalAreaSide → Blocked J 3) := by
    have cont (k : Fin 2) : Continuous (fun z : Plane => z k) := PiLp.continuous_apply _ _ _
    have closed : IsClosed (square equalAreaSide) :=
      (isClosed_le continuous_const (cont 0)).inter ((isClosed_le (cont 0) continuous_const).inter
        ((isClosed_le continuous_const (cont 1)).inter (isClosed_le (cont 1) continuous_const)))
    obtain ⟨l, r, d, u⟩ := closed.closure_eq.le
      (frontier_subset_closure ((J.junctionExact _ _).mp hp).1)
    have h (e : p 1 = 0 ∨ p 1 = equalAreaSide) : p 0 ∈ Ioo 0 equalAreaSide :=
      ⟨l.lt_of_ne fun t => np ⟨.inl t.symm, e⟩, r.lt_of_ne fun t => np ⟨.inr t, e⟩⟩
    have v (e : p 0 = 0 ∨ p 0 = equalAreaSide) : p 1 ∈ Ioo 0 equalAreaSide :=
      ⟨d.lt_of_ne fun t => np ⟨e, .inl t.symm⟩, u.lt_of_ne fun t => np ⟨e, .inr t⟩⟩
    refine ⟨fun e => ⟨_, h (.inl e), ?_⟩, fun e => ⟨_, h (.inr e), ?_⟩,
      fun e => ⟨_, v (.inl e), ?_⟩, fun e => ⟨_, v (.inr e), ?_⟩⟩
    · rwa [show sqEdge 0 (p 0) = p from plane_eq (by simp) (by simp [e])]
    · rwa [show sqEdge 1 (p 0) = p from plane_eq (by simp) (by simp [e])]
    · rwa [show sqEdge 2 (p 1) = p from plane_eq (by simp [e]) (by simp)]
    · rwa [show sqEdge 3 (p 1) = p from plane_eq (by simp [e]) (by simp)]
  obtain ⟨x0, x1, x2, x3⟩ := one x (sites.ge (by simp)) nx
  obtain ⟨y0, y1, y2, y3⟩ := one y (sites.ge (by simp)) ny
  rcases across with h | h | h | h
  · exact .inl ⟨x0 h.1, y1 h.2⟩
  · exact .inl ⟨y0 h.1, x1 h.2⟩
  · exact .inr ⟨x2 h.1, y3 h.2⟩
  · exact .inr ⟨y2 h.1, x3 h.2⟩

theorem initial_outer (a : Occ F) :
    (layout F).lines.whole a ∈ initial F ↔ a ∈ (layout F).outer := by
  constructor
  · intro mem
    obtain ⟨p, hp, eq⟩ := Finset.mem_map.mp mem
    have same : p = a := congrArg Band.label eq
    exact same ▸ hp
  · intro h
    exact Finset.mem_map.mpr ⟨a, h, rfl⟩

def Across (i j : Fin 4) :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)

theorem opposite_of_free (blocked : BlockedPair J) (hi : ¬ Blocked J i)
    (hj : ¬ Blocked J j) (ne : i ≠ j) : Across i j := by
  unfold Across
  rcases blocked with h | h
  · have ni : i ≠ 0 ∧ i ≠ 1 := ⟨fun e => hi (e.symm ▸ h.1), fun e => hi (e.symm ▸ h.2)⟩
    have nj : j ≠ 0 ∧ j ≠ 1 := ⟨fun e => hj (e.symm ▸ h.1), fun e => hj (e.symm ▸ h.2)⟩
    omega
  · have ni : i ≠ 2 ∧ i ≠ 3 := ⟨fun e => hi (e.symm ▸ h.1), fun e => hi (e.symm ▸ h.2)⟩
    have nj : j ≠ 2 ∧ j ≠ 3 := ⟨fun e => hj (e.symm ▸ h.1), fun e => hj (e.symm ▸ h.2)⟩
    omega

theorem Across.disjoint (opp : Across i j) : Disjoint (squareSide i) (squareSide j) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s, _, rfl⟩ ⟨t, _, e⟩
  have h := congrArg (fun p : Plane => p 1) e
  have v := congrArg (fun p : Plane => p 0) e
  rcases opp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [side_pos.ne', side_pos.ne] at h v

namespace Assignment
variable {A : Type} (L : Assignment A)

/-- Each endpoint of the receiving band is in the component of an endpoint
of the sending band. The orientation is allowed to reverse. -/
def Receives (a b : Occ F) :=
  ∀ t, t = 0 ∨ t = len b.2 → ∃ s, (s = 0 ∨ s = len a.2) ∧
    L.locate (siteAt a s) = L.locate (siteAt b t)

theorem receives (H : L.Geometry J S) (ends : L.KeepsEnds F)
    (leg : (system J S).straight.Leg ((layout F).lines.whole a) ((layout F).lines.whole b))
    (gap : Band.Gap ((system J S).straight.points (system J S).matching.regular)
      ((layout F).lines.whole a))
    (eq : ((layout F).lines.whole a).rad = ((layout F).lines.whole b).rad) :
    L.Receives a b := by
  have lo := L.leg_end H ends leg gap (.inl rfl)
  have hi := L.leg_end H ends leg gap (.inr rfl)
  rcases leg.endpoints eq with ⟨l, h⟩ | ⟨l, h⟩ <;> rw [l] at lo <;> rw [h] at hi
  · rintro t (rfl | rfl)
    · exact ⟨_, .inl rfl, lo⟩
    · exact ⟨_, .inr rfl, hi⟩
  · rintro t (rfl | rfl)
    · exact ⟨_, .inr rfl, hi⟩
    · exact ⟨_, .inl rfl, lo⟩

variable [Fintype A] {H : L.Geometry J S} {m jT jS LT LS : ℕ}

theorem mate_square (counts : Counts (L.components J S H).rows m jT jS LT LS)
    (two : total (L.components J S H).rows sd = 2)
    (ha : WholeSide (initial F) i a) (recvs : L.Receives a b)
    (touch : b.1 = false → ∃ t, (t = 0 ∨ t = len b.2) ∧ OuterCorner .source (chart b t)) :
    b.1 = true := by
  by_contra h
  have hb : b.1 = false := Bool.eq_false_iff.mpr h
  obtain ⟨t, ht, tip⟩ := touch hb
  obtain ⟨s, hs, eq⟩ := recvs t ht
  have sep := (L.square_disk J S H counts two (ha.tips hs)).2.2 _ tip
  unfold siteAt at eq
  rw [ha.1, hb] at eq
  exact sep eq.symm

/-- Two distinct opposite sides cannot contribute four tips to one
two-tip disk. The two starting tips and one arriving tip already suffice. -/
theorem separated (counts : Counts (L.components J S H).rows m jT jS LT LS)
    (two : total (L.components J S H).rows sd = 2)
    (ha : WholeSide (initial F) i a) (hb : WholeSide (initial F) j b)
    (opp : Across i j) (recvs : L.Receives a b) :
    L.locate (siteAt a 0) ≠ L.locate (siteAt a (len a.2)) := by
  classical
  intro same
  obtain ⟨s, hs, eq⟩ := recvs 0 (.inl rfl)
  have arrive : L.locate (siteAt a 0) = L.locate (siteAt b 0) := by
    rcases hs with rfl | rfl
    · exact eq
    · exact same.trans eq
  unfold siteAt at same arrive
  rw [ha.1] at same arrive
  rw [hb.1] at arrive
  have count := (L.square_disk J S H counts two (ha.tips (.inl rfl))).2.1
  let V := L.atLevel (L.locate (true, chart a 0)) true (corners .target)
  have p : chart a 0 ∈ V := Finset.mem_filter.mpr
    ⟨(mem_corners _ _).mpr (ha.tips (.inl rfl)), rfl⟩
  have q : chart a (len a.2) ∈ V := Finset.mem_filter.mpr
    ⟨(mem_corners _ _).mpr (ha.tips (.inr rfl)), same.symm⟩
  have r : chart b 0 ∈ V := Finset.mem_filter.mpr
    ⟨(mem_corners _ _).mpr (hb.tips (.inl rfl)), arrive.symm⟩
  have ne := (chart_inj a).ne (pos a.2).ne
  have pair : {chart a 0, chart a (len a.2)} = V := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, p, q]
    · change V.card = 2 at count
      simp [count, ne]
  have mem : chart b 0 ∈ closedBand a := by
    rw [← pair, Finset.mem_insert, Finset.mem_singleton] at r
    rcases r with e | e
    · exact ⟨0, ⟨le_rfl, (pos _).le⟩, e.symm⟩
    · exact ⟨_, ⟨(pos _).le, le_rfl⟩, e.symm⟩
  exact Set.disjoint_left.mp opp.disjoint (ha.2.2.le mem)
    (hb.2.2.le ⟨0, ⟨le_rfl, (pos _).le⟩, rfl⟩)

end Assignment
end CurvedDudeney.Direct.Carrier
