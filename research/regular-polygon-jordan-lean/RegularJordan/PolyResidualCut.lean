import RegularJordan.PolyResidualPolygon
import RegularJordan.PolyMarkedComponents

/-! Derive all actual whole-edge matches, including reverse, by taking the connected
components of the precisely transported punctured owner boundary. -/
noncomputable section
open Set CurvedDudeney CurvedDudeney.Alpha
namespace CurvedJ3.PolyReplace
variable {I E : Type*} {H : Bool→Set Plane} {P : Bool→I→Set Plane} {A : E→Arc} {tag : E→Bool}

structure ResidualCut (d : FiniteSeams H P A tag) (live : E→Prop) (cut : Bool→I→Set Plane) : Prop where
  inactive : ∀ t i (e : Owned d t i), ¬live e.val→(A e.val).carrier⊆cut t i
  ends : ∀ t i (e : LiveEdge d live t i),(A e.val.val).start∈cut t i ∧ (A e.val.val).finish∈cut t i
  avoids : ∀ t i (e : LiveEdge d live t i),Disjoint (Beta.arcOpen (A e.val.val)) (cut t i)

namespace ResidualCut
variable {d : FiniteSeams H P A tag} {live : E→Prop} {cut : Bool→I→Set Plane} (r : ResidualCut d live cut)
include r

theorem open_eq (t : Bool) (i : I) (e : LiveEdge d live t i) :
    (A e.val.val).carrier \ cut t i=Beta.arcOpen (A e.val.val) := by
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    refine ⟨hx,?_⟩
    rintro (h|h)
    · exact hn (h ▸ (r.ends t i e).1)
    · exact hn (h ▸ (r.ends t i e).2)
  · exact fun hx => ⟨hx.1,fun h => disjoint_left.mp (r.avoids t i e) hx h⟩

theorem marked (t : Bool) (i : I) :
    MarkedEdgeCover (fun e : LiveEdge d live t i => (A e.val.val).carrier) (cut t i) where
  closed e := (arc_upstream _).isArc.isClosed
  connected e := by rw [r.open_eq]; exact (arc_upstream _).isConnected_diff
  dense e := by rw [r.open_eq]; exact (arc_upstream _).closure_diff_eq
  meet e f ne x hx := by
    have hn : e.val.val≠f.val.val := fun h => ne (Subtype.ext (Subtype.ext h))
    have hh := d.embedded _ _ hn (e.val.property.1.trans f.val.property.1.symm) x hx.1 hx.2
    rcases hh.1 with h|h
    · exact h ▸ (r.ends t i e).1
    · exact h ▸ (r.ends t i e).2

theorem puncture (t : Bool) (i : I) :
    (⋃ e : LiveEdge d live t i,(A e.val.val).carrier) \ cut t i=frontier (P t i) \ cut t i := by
  rw [d.exactRim]
  ext x
  constructor
  · rintro ⟨he,hn⟩
    obtain ⟨e,hx⟩ := mem_iUnion.mp he
    exact ⟨mem_ownerCycle.mpr ⟨e.val.val,e.val.property.1,e.val.property.2,hx⟩,hn⟩
  · rintro ⟨he,hn⟩
    obtain ⟨e,ht,ho,hx⟩ := mem_ownerCycle.mp he
    let f : Owned d t i := ⟨e,ht,ho⟩
    have hl : live f.val := by
      by_contra h
      exact hn (r.inactive t i f h hx)
    exact ⟨mem_iUnion.mpr ⟨⟨f,hl⟩,hx⟩,hn⟩

theorem whole_matches [Finite E] (g : I→Plane ≃ᵢ Plane)
    (h : ∀ i,g i '' (frontier (P false i) \ cut false i) = frontier (P true i) \ cut true i) :
    MatchesLive d g live := by
  intro i
  let A' (t : Bool) (e : LiveEdge d live t i) := (A e.val.val).carrier
  have he : (g i).toHomeomorph '' ((⋃ e,A' false e) \ cut false i)=((⋃ e,A' true e) \ cut true i) := by
    rw [r.puncture,r.puncture]; exact h i
  refine ⟨edge_matches_from_punctured_eq (r.marked false i) (r.marked true i) (g i).toHomeomorph he,?_⟩
  intro f
  have inv : (g i).toHomeomorph.symm '' ((⋃ e,A' true e) \ cut true i)=((⋃ e,A' false e) \ cut false i) := by
    rw [←he,image_image]; simp
  obtain ⟨e,hh⟩ := edge_matches_from_punctured_eq (r.marked true i) (r.marked false i)
    (g i).toHomeomorph.symm inv f
  refine ⟨e,?_⟩
  change (g i).toHomeomorph '' (A e.val.val).carrier=_
  rw [←hh,image_image]; simp

end ResidualCut
end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.ResidualCut.whole_matches
