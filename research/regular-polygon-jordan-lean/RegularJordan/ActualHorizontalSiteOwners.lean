import RegularJordan.ActualHorizontalLocation
/-! An actual component cannot consist only of a single unused owner:
every uncut owner meets a *different* owner at a true multi-site, at
which every owner's retained part survives. No assumption about finite
length/tangents or about connectivity of abstract boundary flags occurs. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

theorem middle_no_site (b : Bool) (v : Visit d) {x : Plane} (hx : x∈middle b v) :
    x∉Physical.sites (d.cuts b) := by
  obtain ⟨_,⟨t,ht,rfl⟩,rfl⟩ := hx
  obtain ⟨u,tag,key⟩ := time_state b v (v.1.trim.2 ht)
  have ns : u.1.2.2∉Physical.sites (d.cuts u.1.1) := (v.1.at_seam (v.1.trim.2 ht) u ⟨v.2,key⟩).2
  have hm := congrArg (fun c : Bool => Physical.sites (d.cuts c)) tag
  rw [hm,(key_position tag key).2] at ns
  exact ns

/-- All real owners present at an original multisite have a true surviving
slot there. This is stronger than existence of one unspecified label. -/
theorem every_owner_at_site (b : Bool) {i : Fin 3} {x : Plane} (hi : x∈frontier (piece D b i))
    (site : x∈Physical.sites (d.cuts b)) : ∃ q : Pieces d, q.1=i ∧ x∈placed d b q := by
  obtain ⟨z,hz,rfl⟩ := (put_frontier b i).ge hi
  have live : z∈remaining d i := by
    refine ⟨hz,?_⟩
    intro hit
    obtain ⟨v,hv⟩ := mem_iUnion.mp hit
    apply middle_no_site b v.1 _ site
    exact ⟨z,hv.1,by rw [v.2]⟩
  obtain ⟨j,hj,_⟩ := (unique_piece d i z).mp live
  exact ⟨⟨i,j⟩,rfl,z,hj,rfl⟩

theorem distinct_at_site (b : Bool) {i : Fin 3} {x : Plane} (hi : x∈frontier (piece D b i))
    (site : x∈Physical.sites (d.cuts b)) : ∃ j≠i, x∈frontier (piece D b j) := by
  let H := partition D b
  have ge : 2≤(Physical.owners (piece D b) x).card := by
    rcases Finset.mem_union.mp site with rim|inner
    · exact ((Physical.mem_rimSites H _ x).mp rim).2
    · have eq := ((Physical.mem_innerSites H _ x).mp inner).2; omega
  obtain ⟨j,jh,k,kh,ne⟩ := Finset.one_lt_card.mp (show 1<(Physical.owners (piece D b) x).card by omega)
  have make (t : Fin 3) (ht : t∈Physical.owners (piece D b) x) (ti : t≠i) :
      ∃ j≠i, x∈frontier (piece D b j) :=
    ⟨t,ti,H.common_frontier ti (Physical.mem_owners.mp ht) ((H.closed i).closure_eq.le hi.1)⟩
  by_cases ji : j=i
  · exact make k kh (fun ki => ne (ji.trans ki.symm))
  · exact make j jh ji

#print axioms every_owner_at_site
#print axioms distinct_at_site
end RegularJordan.ActualSlots.HLevel
