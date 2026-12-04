import CurvedDudeney.TaggedProjection

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta

/-- Components of the retained corner graph; the relation lives on tagged
sites and never identifies sites merely by their numerical coordinates. -/
def sameComponent {D : Three} (G : RetainedDiagram D) (a b : DiagramSite G) : Prop :=
  Relation.ReflTransGen (cornerLink G) a b

theorem cornerLink_symm {D : Three} {G : RetainedDiagram D} {a b : DiagramSite G}
    (h : cornerLink G a b) : cornerLink G b a := by
  obtain ⟨e,he⟩ := h
  exact ⟨e, he.symm⟩

theorem sameComponent_symm {D : Three} {G : RetainedDiagram D} {a b : DiagramSite G}
    (h : sameComponent G a b) : sameComponent G b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (cornerLink_symm h)).trans ih

theorem sameComponent_trans {D : Three} {G : RetainedDiagram D}
    {a b c : DiagramSite G} (h : sameComponent G a b) (j : sameComponent G b c) :
    sameComponent G a c := h.trans j

/-- Both endpoint slots are connected across placements. For the start
slot use the preceding intrinsic retained corner, not a new graph edge. -/
theorem congruent_slot_component {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : RetainedProvenance B G O) (e : Fin G.edgeCount) (b : Bool) :
    sameComponent G ⟨.source,G.site .source e b⟩ ⟨.target,G.site .target e b⟩ := by
  cases b with
  | true => exact .single ⟨e, Or.inl ⟨rfl,rfl⟩⟩
  | false =>
    have hs := P.siteCorner .source (G.next.symm e)
    have ht := P.siteCorner .target (G.next.symm e)
    rw [Equiv.apply_symm_apply] at hs ht
    rw [← hs, ← ht]
    exact .single ⟨G.next.symm e, Or.inl ⟨rfl,rfl⟩⟩

/-- True overlapping slots share the actual tag, or the virtual germ
equivalence class. A mixed artificial/actual pair must be excluded by the
geometric path construction. -/
theorem overlap_same_site {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : RetainedProvenance B G O) (c : Placement) (e f : Fin G.edgeCount) (b : Bool)
    (h : O.twin (c,e) = (c,f)) (hn : O.twin (c,e) ≠ (c,e))
    (ha : P.artificial c (G.site c e b) =
      P.artificial c (G.site c f (if O.flip (c,e) then !b else b))) :
    G.site c e b = G.site c f (if O.flip (c,e) then !b else b) := by
  cases hv : P.artificial c (G.site c e b) with
  | false =>
    apply (P.actualSiteEq c e f b _ hv (ha.symm.trans hv)).2
    simpa only [h] using O.coords (c,e) b hn
  | true =>
    apply (P.virtualSiteEq c e f b _ hv (ha.symm.trans hv)).2
    exact .single (Or.inr ⟨h,hn,rfl⟩)

/-- The component of a named site is represented by its least named
index. Unnamed sites are still included in the graph connectivity. -/
def componentNames {D : Three} {G : RetainedDiagram D} {M : Model}
    (name : Fin M.degrees.length → DiagramSite G) (i : Fin M.degrees.length) :
    Finset (Fin M.degrees.length) := by
  classical
  exact Finset.univ.filter fun j => sameComponent G (name i) (name j)

theorem mem_componentNames {D : Three} {G : RetainedDiagram D} {M : Model}
    (name : Fin M.degrees.length → DiagramSite G) (i j : Fin M.degrees.length) :
    j ∈ componentNames name i ↔ sameComponent G (name i) (name j) := by
  classical
  simp [componentNames]

theorem componentNames_nonempty {D : Three} {G : RetainedDiagram D} {M : Model}
    (name : Fin M.degrees.length → DiagramSite G) (i : Fin M.degrees.length) :
    (componentNames name i).Nonempty :=
  ⟨i,(mem_componentNames name i i).2 .refl⟩

def coverFromComponents {D : Three} {G : RetainedDiagram D} {M : Model}
    (name : Fin M.degrees.length → DiagramSite G) : Cover M where
  block := fun i => (componentNames name i).min' (componentNames_nonempty name i)

theorem coverFromComponents_correct {D : Three} {G : RetainedDiagram D} {M : Model}
    (name : Fin M.degrees.length → DiagramSite G) (i j : Fin M.degrees.length) :
    (coverFromComponents name).block i = (coverFromComponents name).block j ↔
      sameComponent G (name i) (name j) := by
  classical
  constructor
  · intro h
    have hi : (coverFromComponents name).block i ∈ componentNames name i :=
      Finset.min'_mem _ (componentNames_nonempty name i)
    have hj : (coverFromComponents name).block j ∈ componentNames name j :=
      Finset.min'_mem _ (componentNames_nonempty name j)
    rw [← h] at hj
    exact sameComponent_trans ((mem_componentNames name i _).1 hi)
      (sameComponent_symm ((mem_componentNames name j _).1 hj))
  · intro h
    have he : componentNames name i = componentNames name j := by
      ext k
      simp only [mem_componentNames]
      exact ⟨fun hk => sameComponent_trans (sameComponent_symm h) hk,
        fun hk => sameComponent_trans h hk⟩
    apply le_antisymm
    · apply Finset.min'_le
      rw [he]
      exact Finset.min'_mem _ (componentNames_nonempty name j)
    · apply Finset.min'_le
      rw [← he]
      exact Finset.min'_mem _ (componentNames_nonempty name i)

end CurvedDudeney.Delta
