import Mathlib.Data.Set.Lattice

/-!
# From intrinsic cut data to the physical boolean-tagged cut set

At a marked physical site we only need every incident owner to have
*either* retained membership *or* a residual seed. Retained membership
alone can differ there. The global physical cut set nevertheless has
exactly the right restriction to each actual rim.
-/
open Set
namespace CurvedJ3.PolyReplace

theorem restrict_union_of_incident_cuts {X I : Type*} (C F Z : I→Set X)
    (hF : ∀ i,F i⊆C i) (hZ : ∀ i,Z i⊆C i)
    (hcompat : ∀ i j x,x∈C i → x∈C j → x∈F i ∪ Z i → x∈F j ∪ Z j) (i : I) :
    C i ∩ ((⋃ j,F j) ∪ ⋃ j,Z j)=F i ∪ Z i := by
  ext x
  constructor
  · rintro ⟨hC,hf|hz⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hf
      exact hcompat j i x (hF j hj) hC (Or.inl hj)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact hcompat j i x (hZ j hj) hC (Or.inr hj)
  · rintro (hf|hz)
    · exact ⟨hF i hf,Or.inl (mem_iUnion.mpr ⟨i,hf⟩)⟩
    · exact ⟨hZ i hz,Or.inr (mem_iUnion.mpr ⟨i,hz⟩)⟩

/-- The checking rule matches the proof: ordinary incidence preserves F
and propagates outside-F bad endpoints; a true marked site seeds every
incident owner still outside F. No common-F condition at marked sites. -/
theorem physical_puncture_of_intrinsic {X I : Type*} (C F Z : I→Set X) (sites : Set X)
    (hF : ∀ i,F i⊆C i) (hZ : ∀ i,Z i⊆C i)
    (hf : ∀ i j x,x∈C i → x∈C j → x∉sites → x∈F i → x∈F j)
    (hz : ∀ i j x,x∈C i → x∈C j → x∉sites → x∉F i → x∈Z i → x∈F j ∪ Z j)
    (hsite : ∀ i x,x∈C i → x∈sites → x∉F i → x∈Z i) (i : I) :
    C i \ ((⋃ j,F j) ∪ ⋃ j,Z j)=C i \ (F i ∪ Z i) := by
  classical
  have hinv (k j : I) (x : X) (hk : x∈C k) (hj : x∈C j) (hm : x∈F k ∪ Z k) :
      x∈F j ∪ Z j := by
    by_cases hs : x∈sites
    · by_cases hfj : x∈F j
      · exact Or.inl hfj
      · exact Or.inr (hsite j x hj hs hfj)
    · by_cases hfk : x∈F k
      · exact Or.inl (hf k j x hk hj hs hfk)
      · exact hz k j x hk hj hs hfk (hm.resolve_left hfk)
  have he := restrict_union_of_incident_cuts C F Z hF hZ hinv i
  ext x
  constructor
  · exact fun h => ⟨h.1,fun hi => h.2 ((he.symm ▸ hi : x∈C i ∩ ((⋃ j,F j) ∪ ⋃ j,Z j)).2)⟩
  · exact fun h => ⟨h.1,fun hi => h.2 (he ▸ (show x∈C i ∩ ((⋃ j,F j) ∪ ⋃ j,Z j) from ⟨h.1,hi⟩))⟩

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.physical_puncture_of_intrinsic
