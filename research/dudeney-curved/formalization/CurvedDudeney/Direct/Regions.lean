import CurvedDudeney.Direct.Branches
import CurvedDudeney.Direct.Retained

/-!
Count cuts inside any region of the two physical level graphs closed
under the retained cylinder fibers. For a complementary component the
removed strips may be any subintervals of regular return trajectories.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta ExteriorGap
open scoped Classical
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  (J : IncidenceGeometry I) (S : SkeletonCertificate F)

def Retains (P : Set (Bool × Plane)) : Prop :=
  ∀ x : Pt F, ¬ (system J S).matching.onReturn x →
    (layout F).site x ∈ P → (layout F).site (Lines.swap x) ∈ P

theorem switch_site (x : Pt F) : (layout F).site (Lines.switch x) = (layout F).site x := by
  by_cases h : Lines.switch x = x
  · rw [h]
  · exact (((layout F).overlap_iff _ _).mp (Lines.switch_overlap h)).1.symm

theorem hit_in_region {P : Set (Bool × Plane)} (closed : Retains J S P)
    (x : Pt F) (hx : x ∈ cuts J S) (inside : (layout F).site x ∈ P) :
    (layout F).site ((system J S).matching.hit x) ∈ P := by
  let M := (system J S).matching
  have mem : x ∈ M.cuts := by simpa only [cuts, Set.Finite.mem_toFinset] using hx
  obtain ⟨⟨n, _, eq⟩, through⟩ := M.hit_spec mem
  rw [← eq] at through ⊢
  apply M.propagate through (fun y => (layout F).site y ∈ P) inside
  intro y free hy
  change (layout F).site (Lines.switch (Lines.swap y)) ∈ P
  rw [switch_site]
  exact closed y free hy

def cutsIn (P : Set (Bool × Plane)) :=
  (cuts J S).filter fun x => (layout F).site x ∈ P

def branchesIn (P : Set (Bool × Plane)) := (branchSites J).filter fun z => z ∈ P

/-- Local cut bound with no assumption about the first stop. -/
theorem region_bound {P : Set (Bool × Plane)} (closed : Retains J S P) :
    (cutsIn J S P).card ≤ (branchesIn J P).card := by
  apply local_cuts J S _ _ (Finset.filter_subset _ _)
  intro x hx
  obtain ⟨mem, inside⟩ := Finset.mem_filter.mp hx
  have h : x ∈ (system J S).matching.cuts := by
    simpa only [cuts, Set.Finite.mem_toFinset] using mem
  have stop := ((system J S).matching.hit_spec h).2
  exact Finset.mem_filter.mpr
    ⟨triple_subset J (Physical.stop_marked (incidence J S)
      ⟨(Lines.switch_fixed _).mp stop.1, stop.2⟩), hit_in_region J S closed x mem inside⟩

end CurvedDudeney.Direct.Carrier
