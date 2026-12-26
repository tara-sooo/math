import RegularJordan.ActualClasses
import RegularJordan.ActualHorizontalLocation
import RegularJordan.ActualHorizontalSkeleton

/-! There are exactly four units on each actual placement, after
partitioning the true meeting sites by the connected component of the
surviving material. A common point is counted once, with its actual
multiplicity, not once per incident owner. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Accounting
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Horizontal HLevel
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

theorem on_owner {Z : Set Plane} {P : Fin 3 → Set Plane} (h : Physical.Partition Z P)
    (T : TwoCuts Z P) {x : Plane} (hx : x∈Physical.sites T) :
    ∃ i, x∈frontier (P i) := by
  rcases Finset.mem_union.mp hx with r|q
  · rcases Finset.mem_union.mp r with a|b
    · exact ⟨_,(Physical.firstEndpoint_site h T a).2⟩
    · exact ⟨_,(Physical.secondEndpoint_site h T (Finset.mem_filter.mp b).1).2.1⟩
  · exact ⟨_,(Physical.secondEndpoint_site h T (Finset.mem_filter.mp q).1).2.1⟩

theorem original_seen (b : Bool) {x : Plane} (hx : x∈Physical.sites (d.cuts b)) :
    ∃ a : ActualSlots.State d,site a=(b,x) := by
  obtain ⟨i,hi⟩ := on_owner (partition D b) (d.cuts b) hx
  obtain ⟨z,hz,rfl⟩ := (put_frontier b i).ge hi
  have live : z∈remaining d i := by
    refine ⟨hz,?_⟩
    intro hit
    obtain ⟨⟨v,own⟩,hv⟩ := mem_iUnion.mp hit
    obtain ⟨t,ht,eq⟩ := hv.1
    change v.coord t=z at eq
    obtain ⟨u,tag,key⟩ := time_state b v (v.1.trim.2 ht)
    have ns : u.1.2.2∉Physical.sites (d.cuts u.1.1) :=
      (v.1.at_seam (v.1.trim.2 ht) u ⟨v.2,key⟩).2
    rw [tag,(key_position tag key).2] at ns
    apply ns
    change put D b v.owner (v.coord t) ∈ _
    rwa [own,eq]
  obtain ⟨j,hj,_⟩ := (unique_piece d i z).mp live
  let a : ActualSlots.State d := ⟨b,⟨i,j⟩,z,hj⟩
  exact ⟨a,Prod.ext rfl (pos_formula a)⟩

theorem total_resource {Z : Set Plane} {P : Fin 3 → Set Plane} (h : Physical.Partition Z P)
    (T : TwoCuts Z P) : ∑ x∈Physical.sites T, resource T x=4 := by
  classical
  have sep : Disjoint (Physical.rimSites T) (Physical.innerSites T) := by
    apply Finset.disjoint_left.mpr
    intro x xr xi
    exact ((Physical.mem_rimSites h T x).mp xr).1.2 ((Physical.mem_innerSites h T x).mp xi).1
  have r : ∑ x∈Physical.rimSites T, resource T x =
      ∑ x∈Physical.rimSites T, ((Physical.owners P x).card-1) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [resource,if_pos ((Physical.mem_rimSites h T x).mp hx).1]
  have s : ∑ x∈Physical.innerSites T, resource T x = (Physical.innerSites T).card := by
    calc
      _ = ∑ _x∈Physical.innerSites T, (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro x hx
        have nf : x∉frontier Z := fun k => k.2 ((Physical.mem_innerSites h T x).mp hx).1
        simp [resource,nf,hx]
      _ = _ := by simp
  rw [Physical.sites,Finset.sum_union sep,r,s]
  exact Physical.resource_four h T

/-- This uses an actual State over every point; it cannot over-count
distinct original tips that have the same component label. -/
theorem by_component (d : System D) (b : Bool) :
    ∑ c : Component d, ∑ x∈(Physical.sites (d.cuts b)).filter
       (fun x => contains c.out (b,x)), resource (d.cuts b) x = 4 :=
  (sum_sites (Physical.sites (d.cuts b)) (fun x=>(b,x)) (resource (d.cuts b))
    (fun _ hx => original_seen b hx)).trans (total_resource (partition D b) (d.cuts b))

#print axioms original_seen
#print axioms by_component
end RegularJordan.ActualSlots.Accounting
