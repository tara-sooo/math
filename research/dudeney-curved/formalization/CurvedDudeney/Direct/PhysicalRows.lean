import CurvedDudeney.Direct.Components
import CurvedDudeney.Direct.PolygonCount

/-!
Build the numeric row of each complementary component from the tagged
physical vertices, branch sites and return cuts. Only the component of
each site and the rank of each component need to be specified.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta DiskCount
open scoped Classical

def corners : Placement → Finset Plane
  | .source => {xy 0 0, xy 2 0, xy 1 (Real.sqrt 3)}
  | .target => {xy 0 0, xy equalAreaSide 0, xy 0 equalAreaSide, xy equalAreaSide equalAreaSide}

private theorem xy_eq {x y u v : ℝ} : xy x y = xy u v ↔ x = u ∧ y = v := by
  exact ⟨fun h => ⟨congrArg (fun z : Plane => z 0) h, congrArg (fun z : Plane => z 1) h⟩,
    fun h => plane_eq h.1 h.2⟩

theorem mem_corners (c : Placement) (p : Plane) : p ∈ corners c ↔ OuterCorner c p := by
  have eq (x y : ℝ) : p = xy x y ↔ p 0 = x ∧ p 1 = y :=
    ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => plane_eq h.1 h.2⟩
  cases c
  · simp only [corners, Finset.mem_insert, Finset.mem_singleton, eq, OuterCorner]
  · simp only [corners, Finset.mem_insert, Finset.mem_singleton, eq, OuterCorner]
    simp only [or_and_right, and_or_left, or_assoc]

theorem corners_source : (corners .source).card = 3 := by
  unfold corners
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals norm_num [xy_eq]

theorem corners_target : (corners .target).card = 4 := by
  unfold corners
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  all_goals simp [xy_eq, side_pos.ne, side_pos.ne']

variable {D : Three} {I : Incidence D} {F : Skeleton I} {A : Type} [Fintype A]

/-- Assign the two level graphs to the complementary components. Values
away from sites of interest do not affect the counts. -/
structure Assignment (A : Type) where
  locate : Bool × Plane → A
  rank : A → ℕ

namespace Assignment
variable (L : Assignment A) (J : IncidenceGeometry I) (S : SkeletonCertificate F)

def region (i : A) := {z | L.locate z = i}

def atLevel (i : A) (b : Bool) (V : Finset Plane) :=
  V.filter fun z => L.locate (b, z) = i

def flats (i : A) (b : Bool) :=
  (L.atLevel i b (flatJunctions J (phaseOfBit b))).card +
    ((cutsIn J S (L.region i)).filter fun x => x.label.1 = b).card

def row (i : A) : Row where
  rank := L.rank i
  t := (L.atLevel i false (corners .source)).card
  s := (L.atLevel i true (corners .target)).card
  split := (L.atLevel i true (splitTips J .target)).card
  ft := L.flats J S i false
  fs := L.flats J S i true
  b := (branchesIn J (L.region i)).card
  k := (cutsIn J S (L.region i)).card

theorem total_atLevel (b : Bool) (V : Finset Plane) :
    ∑ i, (L.atLevel i b V).card = V.card := by
  unfold atLevel
  rw [Finset.sum_card_fiberwise_eq_card_filter _ _ (fun z => L.locate (b, z))]
  simp

omit [Fintype A] in
theorem split_le (i : A) : (L.row J S i).split ≤ (L.row J S i).s := by
  change (L.atLevel i true (splitTips J .target)).card ≤ (L.atLevel i true (corners .target)).card
  apply Finset.card_le_card
  intro z hz
  obtain ⟨mem, loc⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨(mem_corners _ _).mpr (Finset.mem_filter.mp mem).2, loc⟩

/-- The remaining topological inputs. No exterior or component counts
are fields of this certificate. -/
structure Geometry : Prop where
  retained : ∀ i, Retains J S (L.region i)
  cells : ∀ i, Nonempty (Cells (L.row J S i))
  angle : ∀ i, L.rank i = 0 →
    (2*((L.row J S i).t : ℤ) - 3*((L.row J S i).s : ℤ) +
      6*(((L.row J S i).ft : ℤ) - ((L.row J S i).fs : ℤ))) % 12 = 0

def components (H : L.Geometry J S) : Components J S A where
  locate := L.locate
  row := L.row J S
  retained := H.retained
  branches _ := rfl
  cuts _ := rfl
  triangle := (L.total_atLevel false _).trans corners_source
  square := (L.total_atLevel true _).trans corners_target
  split_le := L.split_le J S
  cells i := (H.cells i).some
  angle := H.angle

theorem total_split (H : L.Geometry J S) :
    total (L.components J S H).rows Row.split = (splitTips J .target).card :=
  ((L.components J S H).sum_rows _).trans (L.total_atLevel true _)

/-- When two disks contain only square tips, each square corner belongs
to a disk with just two square corners and no triangle corner. -/
theorem square_disk (H : L.Geometry J S) {m jT jS LT LS : ℕ}
    (counts : Counts (L.components J S H).rows m jT jS LT LS)
    (two : total (L.components J S H).rows sd = 2) {p : Plane} (hp : OuterCorner .target p) :
    let i := L.locate (true, p)
    L.rank i = 0 ∧ (L.atLevel i true (corners .target)).card = 2 ∧
      ∀ q, OuterCorner .source q → L.locate (false, q) ≠ i := by
  let i := L.locate (true, p)
  have mem : L.row J S i ∈ (L.components J S H).rows :=
    List.mem_map.mpr ⟨i, by simp, rfl⟩
  have pos : 0 < (L.row J S i).s := by
    exact Finset.card_pos.mpr (show (L.atLevel i true (corners .target)).Nonempty from
      ⟨p, Finset.mem_filter.mpr ⟨(mem_corners _ _).mpr hp, rfl⟩⟩)
  have eq := (twoSquareDisks counts two _ mem).2
  unfold sd at eq
  split at eq
  · rename_i h
    refine ⟨h.1, eq, fun q hq same => ?_⟩
    have positive : 0 < (L.row J S i).t := by
      exact Finset.card_pos.mpr (show (L.atLevel i false (corners .source)).Nonempty from
        ⟨q, Finset.mem_filter.mpr ⟨(mem_corners _ _).mpr hq, same⟩⟩)
    exact positive.ne' h.2
  · omega

end Assignment
end CurvedDudeney.Direct.Carrier
