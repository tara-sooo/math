import RegularJordan.Refinement

/-! A finite return system for three real closed Jordan pieces cannot leave
two intrinsic owner circles untouched. This uses the complement of the
actual Jordan piece, not a polygonality assumption on its frontier. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan
open Set CurvedDudeney

theorem jordan_exterior_connected {J : Set Plane} (hj : IsJordanPiece J) :
    IsConnected Jᶜ := by
  obtain ⟨C,hC,rfl⟩ := hj
  rw [Alpha.jordanInside_eq_upstream]
  have he : (C ∪ Schoenflies.inside C)ᶜ = Schoenflies.outside C := by
    ext x
    constructor
    · intro hx
      have hc : x ∉ C := fun h' => hx (Or.inl h')
      exact ⟨hc,fun hh => hx (Or.inr ⟨hc,hh⟩)⟩
    · rintro ⟨hn,hb⟩ (hc|hI)
      · exact hn hc
      · exact hb hI.2
  rw [he]
  exact (Alpha.jordan_separates hC).isConnected_outside

/-- A Jordan piece inside a compact host that contains its entire rim
is the entire host. The host itself need not even be a disk here. -/
theorem whole_of_rim {J X : Set Plane} (hj : IsJordanPiece J) (hx : IsCompact X)
    (sub : J⊆X) (rim : frontier X ⊆ J) : J=X := by
  have disj : Disjoint Xᶜ (interior X) :=
    disjoint_left.mpr fun _ hn hi => hn (interior_subset hi)
  have cover : Jᶜ ⊆ Xᶜ ∪ interior X := by
    intro x h
    by_cases hX : x∉X
    · exact Or.inl hX
    · right
      by_contra hi
      exact h (rim ⟨subset_closure (not_not.mp hX),hi⟩)
  have alt := (jordan_exterior_connected hj).isPreconnected.subset_or_subset
    hx.isClosed.isOpen_compl isOpen_interior disj cover
  have outside : Jᶜ ⊆ Xᶜ := alt.resolve_right (by
    intro hin
    obtain ⟨x,hn⟩ := Set.nonempty_compl.mpr hx.ne_univ
    exact hn (interior_subset (hin (fun h => hn (sub h)))))
  exact subset_antisymm sub (fun x hx => by
    by_contra hh
    exact outside hh hx)

/-- No single piece of a nontrivial Jordan partition covers the whole rim. -/
theorem frontier_not_single {ι : Type*} [Finite ι] [Nontrivial ι]
    {X : Set Plane} (P : ι → Set Plane) (j : ∀ i, IsJordanPiece (P i))
    (cov : (⋃ i,P i)=X) (dis : Pairwise fun a b => Disjoint (interior (P a)) (interior (P b)))
    (i : ι) : ¬ frontier X ⊆ P i := by
  intro h
  have sub (a : ι) : P a ⊆ X := fun _ hx => cov ▸ mem_iUnion.mpr ⟨a,hx⟩
  have comp : IsCompact X := cov ▸ isCompact_iUnion fun a => (Alpha.jordanPieceTopology _ (j a)).1
  have he := whole_of_rim (j i) comp (sub i) h
  obtain ⟨b,hbi⟩ := exists_ne i
  obtain ⟨x,hx⟩ := (Alpha.jordanPieceTopology _ (j b)).2.1
  exact disjoint_left.mp (dis hbi) hx ((congrArg interior he).ge (interior_mono (sub b) hx))

/-- Every finite labelling of rim intervals, if it covers the actual host
rim and every interval ends on its named piece, leaves at most one of the
three labels unused. Apply to the full domains of the exterior records,
not to their strictly shrunken middle strips. -/
theorem uncut_at_most_one {ι : Type*} [Fintype ι]
    {X : Set Plane} (P : Fin 3 → Set Plane) (j : ∀ i, IsJordanPiece (P i))
    (cov : (⋃ i,P i)=X) (dis : Pairwise fun a b => Disjoint (interior (P a)) (interior (P b)))
    (I : ι → Set Plane) (lab : ι → Fin 3)
    (hr : frontier X ⊆ ⋃ e,I e) (hi : ∀ e,I e⊆P (lab e)) :
    (Finset.univ \ Finset.univ.image lab).card ≤ 1 := by
  classical
  have h2 : 2 ≤ (Finset.univ.image lab).card := by
    by_contra! h
    obtain ⟨i,hs⟩ := (Finset.card_le_one_iff_subset_singleton).mp (by omega : (Finset.univ.image lab).card≤1)
    apply frontier_not_single P j cov dis i
    intro x hx
    obtain ⟨e,he⟩ := mem_iUnion.mp (hr hx)
    have eq : lab e=i := Finset.mem_singleton.mp (hs (Finset.mem_image_of_mem lab (Finset.mem_univ e)))
    exact eq ▸ hi e he
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  omega

#print axioms whole_of_rim
#print axioms uncut_at_most_one
end RegularJordan
