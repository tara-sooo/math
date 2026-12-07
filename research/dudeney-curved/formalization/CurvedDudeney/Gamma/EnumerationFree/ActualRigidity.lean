import CurvedDudeney.Gamma.EnumerationFree.SevenRigidity
import CurvedDudeney.Eta.EnumerationFree.Terminal

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Gamma
open EnumerationFree Set
open scoped BigOperators Classical

section ActualSites

variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E}

/-- In the synchronized diagram the physical sites are not virtual tags. -/
theorem synchronized_sitePoint_injective (S : SynchronizedIncidence W) (c : Placement) :
    Function.Injective (S.diagram.sitePoint c) := by
  intro s t h
  obtain ⟨e,b,he⟩ := S.allSites c s
  obtain ⟨f,d,hf⟩ := S.allSites c t
  rw [← he,← hf]
  apply (S.siteEq c e f b d).mpr
  rw [← S.diagram.siteCoordinates,← S.diagram.siteCoordinates,he,hf]
  exact h

/-- The degree of the full corner multigraph is exactly the actual
owner count. Distinct corners with the same opposite site are retained. -/
theorem synchronized_degree_eq_owners (S : SynchronizedIncidence W)
    (c : Placement) (s : Fin (S.diagram.siteCount c)) :
    arcDegree S.diagram c s = (actualOwners D c (S.diagram.sitePoint c s)).card := by
  classical
  let A := Finset.univ.filter (fun e : Fin S.diagram.edgeCount => S.diagram.site c e true = s)
  have hmem (e : Fin S.diagram.edgeCount) :
      e ∈ A ↔ S.diagram.site c e true = s := by simp [A]
  have howner (e : Fin S.diagram.edgeCount) (he : e ∈ A) :
      S.diagram.owner e ∈ actualOwners D c (S.diagram.sitePoint c s) := by
    -- The unique corner at this site for the given owner is also an actual owner:
    -- membership follows directly from the endpoint provenance below.
    have hs := hmem e |>.mp he
    have hv := S.diagram.siteCoordinates c e true
    rw [hs] at hv
    apply (mem_actualOwners D c _ _).mpr
    rw [hv]
    cases c
    · rw [(S.diagram.coordinates e true).1,S.endpoints,S.ownerExact]
      exact (S.arc e).boundary (Beta.arcEnd_mem _ _)
    · rw [(S.diagram.coordinates e true).2,S.endpoints,S.ownerExact]
      exact (D.motion (S.arc e).owner).toHomeomorph.image_frontier _ ▸
        ⟨Beta.arcEnd (S.arc e).arc true,(S.arc e).boundary (Beta.arcEnd_mem _ _),rfl⟩
  have hi : Set.InjOn S.diagram.owner (↑A : Set (Fin S.diagram.edgeCount)) := by
    intro e he f hf h
    have ho := howner e he
    obtain ⟨g,hg,hu⟩ := (S.allOwners c s (S.diagram.owner e)).mp ho
    exact (hu e ⟨rfl,(hmem e).mp he⟩).trans (hu f ⟨h.symm,(hmem f).mp hf⟩).symm
  have hset : A.image S.diagram.owner = actualOwners D c (S.diagram.sitePoint c s) := by
    ext i
    constructor
    · intro hi
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
      exact howner e he
    · intro hi
      obtain ⟨e,he,_⟩ := (S.allOwners c s i).mp hi
      exact Finset.mem_image.mpr ⟨e,(hmem e).mpr he.2,he.1⟩
  unfold arcDegree
  calc
    _ = A.card := by congr 1
    _ = (A.image S.diagram.owner).card := (Finset.card_image_of_injOn hi).symm
    _ = _ := congrArg Finset.card hset

/-- Any trivalent actual corner site is an interior or exterior triple. -/
theorem synchronized_branch_triple (S : SynchronizedIncidence W)
    (c : Placement) (s : Fin (S.diagram.siteCount c))
    (hd : arcDegree S.diagram c s = 3) : TripleSite D c (S.diagram.sitePoint c s) := by
  classical
  let x := S.diagram.sitePoint c s
  have hc : (actualOwners D c x).card = 3 :=
    (synchronized_degree_eq_owners S c s).symm.trans hd
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (actualOwners D c x).card by omega)
  have hm := Alpha.frontierPlacedSubset D c i ((mem_actualOwners D c x i).mp hi)
  have hx : x ∈ outerRegion c := (Alpha.placedCover D c).le (mem_iUnion.mpr ⟨i,hm⟩)
  by_cases h : x ∈ interior (outerRegion c)
  · exact Or.inl ⟨h,hc⟩
  · exact Or.inr ⟨⟨⟨subset_closure hx,h⟩,by omega⟩,hc⟩

/-- Each degree-three site injects into the genuine physical triple set. -/
theorem synchronized_branch_count_le (J : IncidenceGeometry I) (S : SynchronizedIncidence W)
    (c : Placement) :
    (Finset.univ.filter (fun s : Fin (S.diagram.siteCount c) => arcDegree S.diagram c s = 3)).card
      ≤ (Eta.tripleSitesAt J c).card := by
  classical
  let A := Finset.univ.filter (fun s : Fin (S.diagram.siteCount c) => arcDegree S.diagram c s = 3)
  have hi : Set.InjOn (S.diagram.sitePoint c) (↑A : Set (Fin (S.diagram.siteCount c))) :=
    (synchronized_sitePoint_injective S c).injOn
  have hsub : A.image (S.diagram.sitePoint c) ⊆ Eta.tripleSitesAt J c := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    have hd : arcDegree S.diagram c s = 3 := by simpa [A] using hs
    exact (Eta.mem_tripleSitesAt J c _).mpr (synchronized_branch_triple S c s hd)
  calc
    _ = A.card := by congr 1
    _ = (A.image (S.diagram.sitePoint c)).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Counting branch sites by their actual connected component. -/
theorem corner_branch_total (C : CornerComponents E) (c : Placement) :
    (∑ q, C.branches q c) =
      (Finset.univ.filter (fun s : Fin (S.diagram.siteCount c) => arcDegree S.diagram c s = 3)).card := by
  classical
  have h := sum_fiber_card (fun s : Fin (S.diagram.siteCount c) => C.component ⟨c,s⟩)
    (fun s => arcDegree S.diagram c s = 3)
  refine Eq.trans ?_ (h.trans ?_)
  · apply Finset.sum_congr rfl
    intro q _
    unfold CornerComponents.branches
    congr 1
    ext s
    simp only [Finset.mem_filter]
  · congr 1
    ext s
    simp only [Finset.mem_filter]

/-- Physical exterior junctions counted in the cyclic list inject into
the actual incidence junction set. This does not assume exact counts. -/
theorem exterior_junction_count_le (J : IncidenceGeometry I) (E : ExteriorData S)
    (c : Placement) :
    (Finset.univ.filter (fun i : Fin (2*E.m) => (E.leaf i).val.1 = c ∧ E.junction i)).card
      ≤ (J.junctions c).card := by
  classical
  let A := Finset.univ.filter (fun i : Fin (2*E.m) => (E.leaf i).val.1 = c ∧ E.junction i)
  have hm (i : Fin (2*E.m)) :
      i ∈ A ↔ (E.leaf i).val.1 = c ∧ E.junction i := by simp [A]
  have hi : Set.InjOn E.vertex (↑A : Set (Fin (2*E.m))) := by
    intro i hi j hj he
    exact E.vertexInjective i j (((hm i).mp hi).1.trans ((hm j).mp hj).1.symm) he
  have hsub : A.image E.vertex ⊆ J.junctions c := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hc,hj⟩ := (hm i).mp hi
    unfold ExteriorData.junction at hj
    rw [hc] at hj
    exact (J.junctionExact c _).mpr hj
  calc
    _ = A.card := by congr 1
    _ = (A.image E.vertex).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- The degree-three budget needed in the seven-pair proof follows
from the actual port/triple identity in the independent η development. -/
theorem actual_corner_branch_budget (J : IncidenceGeometry I) (C : CornerComponents E) :
    (∑ q, (C.branches q .source + C.branches q .target)) ≤ 8-(E.jT+E.jS) := by
  classical
  have ht : E.jT ≤ (J.junctions .source).card := by
    refine le_trans ?_ (exterior_junction_count_le J E .source)
    unfold ExteriorData.jT ExteriorData.onSource
    apply Finset.card_le_card
    intro i hi
    simpa only [Finset.mem_filter] using hi
  have hs : E.jS ≤ (J.junctions .target).card := by
    refine le_trans ?_ (exterior_junction_count_le J E .target)
    unfold ExteriorData.jS ExteriorData.onSource
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    cases hc : (E.leaf i).val.1
    · exact (hi.1 hc).elim
    · exact ⟨rfl,hi.2⟩
  rw [Finset.sum_add_distrib,corner_branch_total,corner_branch_total]
  have hbT := synchronized_branch_count_le J S .source
  have hbS := synchronized_branch_count_le J S .target
  have hpT := Eta.junction_triple_budget J .source
  have hpS := Eta.junction_triple_budget J .target
  omega

end ActualSites

section ActualExterior

variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}

/-- Both endpoint flags of every synchronized arc are on its actual
physical arc, before any exterior order is considered. -/
theorem synchronized_endpoint_mem (S : SynchronizedIncidence W)
    (c : Placement) (e : Fin S.diagram.edgeCount) (b : Bool) :
    S.diagram.placedVertex c e b ∈ Beta.arcPhysical c (S.arc e) := by
  cases c
  · rw [(S.diagram.coordinates e b).1,S.endpoints]
    exact Beta.arcEnd_mem _ _
  · rw [(S.diagram.coordinates e b).2,S.ownerExact,S.endpoints]
    exact ⟨_,Beta.arcEnd_mem _ _,rfl⟩

/-- Actual start and end of the exterior interval, with both flags retained. -/
theorem exterior_endpoints_mem (E : ExteriorData S) (i : Fin (2*E.m)) :
    E.vertex i ∈ Beta.arcPhysical (E.leaf i).val.1 (S.arc (E.leaf i).val.2) ∧
    E.vertex (E.next i) ∈ Beta.arcPhysical (E.leaf i).val.1 (S.arc (E.leaf i).val.2) := by
  constructor
  · rw [E.vertexStart]
    exact synchronized_endpoint_mem S _ _ _
  · rw [E.vertexEnd]
    exact synchronized_endpoint_mem S _ _ _

theorem exterior_endpoints_on_row (E : ExteriorData S) (i : Fin (2*E.m)) :
    OnExteriorRow (E.leaf i).val.1 (E.side i).val (E.vertex i) ∧
    OnExteriorRow (E.leaf i).val.1 (E.side i).val (E.vertex (E.next i)) :=
  ⟨E.actualSide i (exterior_endpoints_mem E i).1,
    E.actualSide i (exterior_endpoints_mem E i).2⟩

/-- A side of degree one has an actual unique interval whose length
is the demand of that side, by the exact side-order and side-sum laws. -/
theorem exterior_single_side (E : ExteriorData S) (r : Fin 7)
    (h : E.sideDegree r = 1) :
    ∃ i, E.side i = r ∧ (∀ j, E.side j = r → j = i) ∧ E.length i = sideDemand r := by
  classical
  unfold ExteriorData.sideDegree at h
  cases he : E.sideOrder r with
  | nil => simp [he] at h
  | cons i l =>
    have hl : l = [] := by
      have hz : l.length = 0 := by simpa [he] using h
      exact List.length_eq_zero_iff.mp hz
    have hi := (E.sideExact r i).mp (by simp [he])
    have hu (j : Fin (2*E.m)) (hj : E.side j = r) : j = i := by
      have hm := (E.sideExact r j).mpr hj
      simpa [he,hl] using hm
    refine ⟨i,hi,hu,?_⟩
    have hs := E.sideSum r
    rw [Finset.sum_eq_single i] at hs
    · simpa [hi] using hs
    · intro j _ hj
      have hn : E.side j ≠ r := fun hr => hj (hu j hr)
      simp [hn]
    · simp

end ActualExterior
end CurvedDudeney.Gamma
