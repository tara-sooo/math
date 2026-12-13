import CurvedDudeney.Direct.ResidualSites
import CurvedDudeney.Direct.DiskClassification

/-!
Finite labels for the residual cylinders. A node is a connected compact
part of a remaining owner circle, crossed with the vertical interval.
Nodes are joined whenever they meet in either physical placement.
This builds the assignment and its fiber laws before any rank is chosen.
-/
set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier.StripArcs
open Set Beta DiskCount
open scoped Classical
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {J : IncidenceGeometry I} {S : SkeletonCertificate F}
  {G : Finset (Band (Occ F))} {P : (system J S).straight.Pairing G} (B : StripArcs J S P)

abbrev Node := Σ i : Fin 3, ↥(B.pieces i).sets

def meets (v : B.Node) (z : Bool × Plane) :=
  z.2 ∈ placementMotion D (phaseOfBit z.1) v.1 '' v.2.val

def adjacent (u v : B.Node) := ∃ z, B.meets u z ∧ B.meets v z

def Class := Quot B.adjacent

def component (v : B.Node) : B.Class := Quot.mk B.adjacent v

instance : Fintype B.Class := Fintype.ofSurjective B.component (by
  intro c
  refine Quot.inductionOn c ?_
  exact fun v => ⟨v, rfl⟩)

theorem marked_site {b : Bool} {p : Plane} {i : Fin 3}
    (own : i ∈ actualOwners D (phaseOfBit b) p)
    (mark : ActualMark D (phaseOfBit b) p) : ∃ v, B.meets v (b, p) := by
  obtain ⟨x, _, eq⟩ := J.allPlacedBoundary _ _ i own
  have off : (x.owner, x.point) ∉ removed J S P := by
    intro hit
    exact removed_unmarked J S P hit (phaseOfBit b)
      ((J.markExact _ x).mpr (eq.symm ▸ mark))
  obtain ⟨U, hu, inside⟩ := (B.pieces x.owner).covers _ (B.stays x.onBoundary off)
  rw [physical_eq_motion] at eq
  exact ⟨⟨x.owner, U, hu⟩, x.point, inside, eq⟩

private theorem has_node : Nonempty B.Node := by
  let p := Alpha.triangleCorner 0
  have bd : p ∈ frontier (outerRegion .source) := Alpha.triangleCorner_frontier_general 0
  have inside := (Alpha.outerClosed D .source).closure_eq.le (frontier_subset_closure bd)
  obtain ⟨i, mem⟩ := mem_iUnion.mp ((Alpha.placedCover D .source).ge inside)
  obtain ⟨v, _⟩ := B.marked_site (b := false) ((Alpha.actualOwners_at_outer bd i).mpr mem)
    (Or.inl (show OuterCorner .source p from Or.inl ⟨rfl, rfl⟩))
  exact ⟨v⟩

/-- Sites outside the residual cylinders are irrelevant to the assignment. -/
def locate (z : Bool × Plane) : B.Class :=
  B.component (if h : ∃ v, B.meets v z then h.choose else B.has_node.some)

theorem locate_eq (v : B.Node) {z : Bool × Plane} (hz : B.meets v z) :
    B.locate z = B.component v := by
  have existsNode : ∃ w, B.meets w z := ⟨v, hz⟩
  unfold locate
  rw [dif_pos existsNode]
  apply Quot.sound
  exact ⟨z, existsNode.choose_spec, hz⟩

theorem vertical (i : Fin 3) {x : Plane} (hx : x ∈ B.remainder i) (b : Bool) :
    B.locate (b, placementMotion D (phaseOfBit b) i x) =
    B.locate (!b, placementMotion D (phaseOfBit (!b)) i x) := by
  obtain ⟨U, hu, inside⟩ := (B.pieces i).covers x hx
  let v : B.Node := ⟨i, U, hu⟩
  have eq (c : Bool) : B.locate (c, placementMotion D (phaseOfBit c) i x) = B.component v :=
    B.locate_eq v ⟨x, inside, rfl⟩
  exact (eq b).trans (eq (!b)).symm

theorem kept_vertical {a : Occ F} {t : ℝ} (h : kept J S a t) :
    B.locate (siteAt a t) = B.locate (siteAt (other a) t) := by
  have mem : raw a.2 t ∈ (rep a.2).arc.carrier := (raw_image _).le ⟨t, h.1, rfl⟩
  have inside := B.stays ((rep a.2).boundary mem) (kept_avoids_strips J S P h)
  exact B.vertical _ inside a.1

def assignment (rank : B.Class → ℕ) : Assignment B.Class := ⟨B.locate, rank⟩

theorem keeps_ends (rank : B.Class → ℕ) : (B.assignment rank).KeepsEnds F := by
  intro a t endpt
  apply B.kept_vertical
  refine ⟨?_, ?_⟩
  · rcases endpt with rfl | rfl <;> simp [(pos _).le]
  · intro x lab eq
    have hit : x.pos ∈ Ioo 0 (len x.label.2) := x.interior
    rw [lab, eq] at hit
    rcases endpt with rfl | rfl
    · exact (lt_irrefl _ hit.1).elim
    · exact (lt_irrefl _ hit.2).elim

theorem retained (rank : B.Class → ℕ) (i : B.Class) :
    Retains J S ((B.assignment rank).region i) := by
  intro x off mem
  have hit : kept J S x.label x.pos := by
    refine ⟨Ioo_subset_Icc_self x.interior, fun y lab eq => ?_⟩
    have same : y = x := (system J S).straight.unique _ _ lab eq
    rwa [same]
  exact (B.kept_vertical hit).symm.trans mem

/-- For this assignment the remaining geometric obligations are the cell
decomposition with its rank and the angle congruence for disks. -/
theorem classification (rank : B.Class → ℕ)
    (cover : Band.Cover ((system J S).straight.points (system J S).matching.regular) G)
    (cells : ∀ i, Nonempty (Cells ((B.assignment rank).row J S i)))
    (angle : ∀ i, rank i = 0 →
      let p := (B.assignment rank).row J S i
      (2*(p.t : ℤ) - 3*(p.s : ℤ) + 6*((p.ft : ℤ) - (p.fs : ℤ))) % 12 = 0) :
    (P.representatives.card = 6 ∨ P.representatives.card = 7 ∧ (splitTips J .target).card = 0) ∧
    (Finset.univ.filter fun i => rank i = 0).card + 4 = P.representatives.card ∧
    (∀ i, rank i ≤ 1) ∧
    ∃ i, rank i = 0 ∧ ∀ p, OuterCorner .source p → B.locate (false, p) = i := by
  have geom : (B.assignment rank).Geometry J S := ⟨B.retained rank, cells, angle⟩
  obtain ⟨G', Q, cover', cases, count, all⟩ :=
    (B.assignment rank).classification geom (B.keeps_ends rank)
  have eq := cover.unique cover'
  have card : P.representatives.card = Q.representatives.card := by
    have a := P.count
    have b := Q.count
    have same := congrArg Finset.card eq
    omega
  rw [card]
  exact ⟨cases, count, all⟩

end CurvedDudeney.Direct.Carrier.StripArcs
