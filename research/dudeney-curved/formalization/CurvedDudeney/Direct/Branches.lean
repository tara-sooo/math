import CurvedDudeney.Direct.Skeleton

/-!
Branch sites count interior triples and double exterior junctions.
The port budget counts a double junction twice. After charging one
port to each junction, the rest give exactly the branch count.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set
open scoped Classical
variable {D : Three} {I : Incidence D}

def doubles (J : IncidenceGeometry I) (c : Placement) :=
  (J.junctions c).filter fun z => (actualOwners D c z).card = 3

theorem port_count (J : IncidenceGeometry I) (c : Placement) :
    I.portCount c = (J.junctions c).card + (doubles J c).card := by
  rw [J.portExact]
  calc
    _ = ∑ z ∈ J.junctions c,
        (1 + if (actualOwners D c z).card = 3 then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro z hz
      have lo := ((J.junctionExact c z).mp hz).2
      have hi : (actualOwners D c z).card ≤ 3 := by
        simpa using Finset.card_le_univ (actualOwners D c z)
      split <;> omega
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp [doubles]

def branches (J : IncidenceGeometry I) (c : Placement) := J.triples c ∪ doubles J c

theorem level_budget (J : IncidenceGeometry I) (c : Placement) :
    (J.junctions c).card + (branches J c).card = 4 := by
  have disj : Disjoint (J.triples c) (doubles J c) := by
    apply Finset.disjoint_left.mpr
    intro z ht hd
    have out := ((J.junctionExact _ _).mp (Finset.mem_filter.mp hd).1).1
    exact out.2 ((J.tripleExact _ _).mp ht).1
  have h := I.budget c
  rw [port_count J, J.tripleCountExact] at h
  unfold branches
  rw [Finset.card_union_of_disjoint disj]
  omega

def branchSites (J : IncidenceGeometry I) : Finset (Bool × Plane) :=
  (branches J .source).image (fun p => (false, p)) ∪
  (branches J .target).image (fun p => (true, p))

theorem triple_subset (J : IncidenceGeometry I) : tripleSites J ⊆ branchSites J :=
  Finset.union_subset_union
    (Finset.image_mono _ Finset.subset_union_left)
    (Finset.image_mono _ Finset.subset_union_left)

theorem branch_budget (J : IncidenceGeometry I) :
    (J.junctions .source).card + (J.junctions .target).card + (branchSites J).card = 8 := by
  unfold branchSites
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (Prod.mk_right_injective _),
    Finset.card_image_of_injective _ (Prod.mk_right_injective _)]
  · have u := level_budget J .source
    have v := level_budget J .target
    omega
  · apply Finset.disjoint_left.mpr
    rintro p hp hq
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp
    simp at hq

end CurvedDudeney.Direct.Carrier
