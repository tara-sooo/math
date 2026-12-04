import CurvedDudeney.Alpha.RoundTwoImpl

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set unitInterval

theorem arc_of_upstream {A : Set Plane} {p q : Plane}
    (h : Schoenflies.IsArcBetween A p q) :
    ∃ a : Arc, a.carrier = A ∧ a.start = p ∧ a.finish = q := by
  obtain ⟨f, hc, hi, hr, hp, hq⟩ := h
  let a : Arc := ⟨fun t => f t, hc.restrict,
    fun x y he => Subtype.ext (hi x.property y.property he)⟩
  refine ⟨a, ?_, hp, hq⟩
  rw [← hr]
  ext z
  exact ⟨fun ⟨t, ht⟩ => ⟨t, t.property, ht⟩,
    fun ⟨t, ht, he⟩ => ⟨⟨t, ht⟩, he⟩⟩

/-- Choose the last hit before and first hit after an omitted boundary
point. Compactness of the parameter sets, rather than any finiteness
assumption on intersections of Jordan curves, supplies the crosscut. -/
theorem crosscut_in_arc {X A : Set Plane} {p q : Plane}
    (hX : IsClosed X) (hA : Schoenflies.IsArcBetween A p q)
    (hsub : A ⊆ X) (hp : p ∈ frontier X) (hq : q ∈ frontier X)
    (hmiss : ∃ z ∈ A, z ∉ frontier X) :
    ∃ K : Crosscut X, K.arc.carrier ⊆ A := by
  obtain ⟨f, hc, hi, hr, hf0, hf1⟩ := hA
  obtain ⟨z, hz, hz'⟩ := hmiss
  rw [← hr] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  let L : Set ℝ := Icc 0 t ∩ f ⁻¹' frontier X
  let R : Set ℝ := Icc t 1 ∩ f ⁻¹' frontier X
  have hLc : IsCompact L := isCompact_Icc.of_isClosed_subset
    ((hc.mono (Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_frontier) inter_subset_left
  have hRc : IsCompact R := isCompact_Icc.of_isClosed_subset
    ((hc.mono (Icc_subset_Icc ht.1 le_rfl)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_frontier) inter_subset_left
  have hLn : L.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, by
    change f 0 ∈ frontier X
    rwa [hf0]⟩
  have hRn : R.Nonempty := ⟨1, ⟨ht.2, le_rfl⟩, by
    change f 1 ∈ frontier X
    rwa [hf1]⟩
  obtain ⟨a, ha⟩ := hLc.exists_isGreatest hLn
  obtain ⟨b, hb⟩ := hRc.exists_isLeast hRn
  have haI : a ∈ I := ⟨ha.1.1.1, ha.1.1.2.trans ht.2⟩
  have hbI : b ∈ I := ⟨ht.1.trans hb.1.1.1, hb.1.1.2⟩
  have hat : a < t := lt_of_le_of_ne ha.1.1.2 (fun h => hz' (h ▸ ha.1.2))
  have htb : t < b := lt_of_le_of_ne hb.1.1.1 (fun h => hz' (h.symm ▸ hb.1.2))
  have hab : a < b := hat.trans htb
  have hAB : Schoenflies.IsArcBetween (f '' Icc a b) (f a) (f b) := by
    rw [← uIcc_of_le hab.le]
    exact Schoenflies.isArcBetween_subarc_of_injOn_I hc hi haI hbI hab.ne
  obtain ⟨arc, hcar, hs, hf⟩ := arc_of_upstream hAB
  have hsub' : arc.carrier ⊆ A := by
    rw [hcar, ← hr]
    exact image_mono (Icc_subset_Icc haI.1 hbI.2)
  have hstart : arc.start ∈ frontier X := hs.symm ▸ ha.1.2
  have hfinish : arc.finish ∈ frontier X := hf.symm ▸ hb.1.2
  refine ⟨⟨arc, hstart, hfinish, ?_⟩, hsub'⟩
  intro x hx
  have hxX : x ∈ X := hsub (hsub' hx.1)
  have hmem : x ∈ f '' Icc a b := hcar.le hx.1
  obtain ⟨u, hu, rfl⟩ := hmem
  have hau : a < u := lt_of_le_of_ne hu.1 (fun h => hx.2 (by
    rw [← h, ← hs]
    exact mem_insert _ _))
  have hub : u < b := lt_of_le_of_ne hu.2 (fun h => hx.2 (by
    rw [h, ← hf]
    exact mem_insert_of_mem _ (mem_singleton _)))
  have hnot : f u ∉ frontier X := by
    intro h
    by_cases hut : u ≤ t
    · have hm : u ∈ L := ⟨⟨haI.1.trans hu.1, hut⟩, h⟩
      exact (not_lt_of_ge (ha.2 hm)) hau
    · have hm : u ∈ R := ⟨⟨le_of_not_ge hut, hu.2.trans hbI.2⟩, h⟩
      exact (not_lt_of_ge (hb.2 hm)) hub
  by_contra hn
  apply hnot
  rw [hX.frontier_eq]
  exact ⟨hxX, hn⟩

private theorem piece_subset_of_cover {ι : Type*} {X : Set Plane}
    {P : ι → Set Plane} (hcov : (⋃ i, P i) = X) (i : ι) : P i ⊆ X :=
  fun _ hx => hcov.le (mem_iUnion.mpr ⟨i, hx⟩)

private theorem boundary_cover {ι : Type*} {X : Set Plane}
    {P : ι → Set Plane} (hX : IsClosed X) (hP : ∀ i, IsClosed (P i))
    (hcov : (⋃ i, P i) = X) :
    frontier X ⊆ ⋃ i, frontier X ∩ frontier (P i) := by
  intro x hx
  have hxX : x ∈ X := hX.closure_eq.le (frontier_subset_closure hx)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.ge hxX)
  refine mem_iUnion.mpr ⟨i, hx, ?_⟩
  rw [(hP i).frontier_eq]
  exact ⟨hi, fun h => hx.2 (interior_mono (piece_subset_of_cover hcov i) h)⟩

theorem curve_infinite {C : Set Plane} (h : IsJordanCurve C) : C.Infinite := by
  obtain ⟨f, hf, he⟩ := jordanCurve_iff_upstream.mp h
  have hinf : (f '' Ico (0 : ℝ) 1).Infinite :=
    (infinite_image_iff hf.injOn).mpr (Ico_infinite zero_lt_one)
  apply hinf.mono
  rw [← he]
  exact image_mono Ico_subset_Icc_self

/-- If an actual piece boundary has no points in the outer interior, the
piece must be the entire parent: its interior is a component of the
connected outer interior. -/
theorem piece_eq_of_frontier_subset {X A : Set Plane}
    (hX : IsJordanPiece X) (hA : IsJordanPiece A) (hsub : A ⊆ X)
    (hfront : frontier A ⊆ frontier X) : A = X := by
  obtain ⟨hAk, hAn, hAc, hAr, _⟩ := jordanPieceTopology A hA
  obtain ⟨_, _, hXc, hXr, _⟩ := jordanPieceTopology X hX
  obtain ⟨x, hx⟩ := hAn
  have hIsub := interior_mono hsub
  have hfr : frontier (interior A) ∩ interior X = ∅ := by
    have he : frontier (interior A) = frontier A := by
      simp only [frontier, hAr, interior_interior, hAk.isClosed.closure_eq]
    rw [he]
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, hz'⟩
    exact (hfront hz).2 hz'
  have hc := Schoenflies.Plane.connectedComponentIn_eq_of_frontier_disjoint
    isOpen_interior hAc.isPreconnected hIsub hfr hx
  have hfull : connectedComponentIn (interior X) x = interior X :=
    subset_antisymm (connectedComponentIn_subset _ _)
      (hXc.isPreconnected.subset_connectedComponentIn (hIsub hx) subset_rfl)
  rw [← hAr, ← hXr, ← hc, hfull]

/-- Every finite nontrivial Jordan partition has a genuine first cut
contained in an original piece boundary. -/
theorem firstSplit_of_partition {ι : Type*} [Finite ι] [Nontrivial ι]
    {X : Set Plane} {P : ι → Set Plane} (hX : IsJordanPiece X)
    (hP : ∀ i, IsJordanPiece (P i)) (hcov : (⋃ i, P i) = X)
    (hdis : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))) :
    ∃ S : Split X, ∃ i, S.cut.arc.carrier ⊆ frontier (P i) := by
  have hXc := (jordanPieceTopology X hX).1.isClosed
  have hPc (i : ι) := (jordanPieceTopology (P i) (hP i)).1.isClosed
  have hcover := boundary_cover hXc hPc hcov
  have hInf := curve_infinite (jordanPieceTopology X hX).2.2.2.2
  have htwo : ∃ i p q, p ∈ frontier X ∧ p ∈ frontier (P i) ∧
      q ∈ frontier X ∧ q ∈ frontier (P i) ∧ p ≠ q := by
    by_contra hn
    have hss (i : ι) : (frontier X ∩ frontier (P i)).Subsingleton := by
      intro p hp q hq
      by_contra hpq
      exact hn ⟨i, p, q, hp.1, hp.2, hq.1, hq.2, hpq⟩
    exact hInf ((finite_iUnion fun i => (hss i).finite).subset hcover)
  obtain ⟨i, p, q, hp, hpi, hq, hqi, hpq⟩ := htwo
  have hmiss : ∃ z ∈ frontier (P i), z ∉ frontier X := by
    by_contra hn
    have hs : frontier (P i) ⊆ frontier X := fun z hz => by
      by_contra h
      exact hn ⟨z, hz, h⟩
    have he := piece_eq_of_frontier_subset hX (hP i) (piece_subset_of_cover hcov i) hs
    obtain ⟨j, hji⟩ := exists_ne i
    obtain ⟨z, hz⟩ := (jordanPieceTopology (P j) (hP j)).2.1
    have hzX := interior_mono (piece_subset_of_cover hcov j) hz
    exact disjoint_left.mp (hdis hji) hz ((congrArg interior he).ge hzX)
  obtain ⟨A, B, hA, hB, hAB, _⟩ :=
    (jordanCurve_iff_upstream.mp (jordanPieceTopology (P i) (hP i)).2.2.2.2).two_arcs
      hpi hqi hpq
  have hA' : A ⊆ frontier (P i) := subset_union_left.trans hAB.le
  have hB' : B ⊆ frontier (P i) := subset_union_right.trans hAB.le
  have hsub : frontier (P i) ⊆ X :=
    (frontier_subset_closure.trans (hPc i).closure_eq.le).trans (piece_subset_of_cover hcov i)
  obtain ⟨z, hz, hz'⟩ := hmiss
  rcases hAB.ge hz with hzA | hzB
  · obtain ⟨K, hK⟩ := crosscut_in_arc hXc hA (hA'.trans hsub) hp hq ⟨z,hzA,hz'⟩
    obtain ⟨S, hS⟩ := split_of_crosscut hX K
    refine ⟨S, i, ?_⟩
    rw [hS]
    exact hK.trans hA'
  · obtain ⟨K, hK⟩ := crosscut_in_arc hXc hB (hB'.trans hsub) hp hq ⟨z,hzB,hz'⟩
    obtain ⟨S, hS⟩ := split_of_crosscut hX K
    refine ⟨S, i, ?_⟩
    rw [hS]
    exact hK.trans hB'

theorem split_interior_cover {X : Set Plane} (S : Split X) :
    interior X \ S.cut.arc.carrier ⊆ interior S.left ∪ interior S.right := by
  have hLc := (jordanPieceTopology S.left S.leftJordan).1.isClosed
  have hRc := (jordanPieceTopology S.right S.rightJordan).1.isClosed
  rintro x ⟨hx, hn⟩
  rcases S.cover.ge (interior_subset hx) with hL | hR
  · have hnot : x ∉ S.right := fun h => hn (S.meet.le ⟨hL,h⟩)
    have hs : interior X ∩ S.rightᶜ ⊆ S.left := by
      rintro y ⟨hy, hy'⟩
      exact (S.cover.ge (interior_subset hy)).resolve_right hy'
    exact Or.inl ((isOpen_interior.inter hRc.isOpen_compl).subset_interior_iff.mpr hs
      ⟨hx,hnot⟩)
  · have hnot : x ∉ S.left := fun h => hn (S.meet.le ⟨h,hR⟩)
    have hs : interior X ∩ S.leftᶜ ⊆ S.right := by
      rintro y ⟨hy, hy'⟩
      exact (S.cover.ge (interior_subset hy)).resolve_left hy'
    exact Or.inr ((isOpen_interior.inter hLc.isOpen_compl).subset_interior_iff.mpr hs
      ⟨hx,hnot⟩)

/-- Exact allocation of original cells to a split supported on an original
boundary. In particular no original interior is separated by the cut. -/
theorem split_owners {ι : Type*} [Finite ι] {X : Set Plane} {P : ι → Set Plane}
    (hP : ∀ i, IsJordanPiece (P i)) (hcov : (⋃ i, P i) = X)
    (hdis : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j)))
    (S : Split X) {j : ι} (hcut : S.cut.arc.carrier ⊆ frontier (P j)) :
    (∀ i, P i ⊆ S.left ∨ P i ⊆ S.right) ∧
    (∀ i, ¬ (P i ⊆ S.left ∧ P i ⊆ S.right)) ∧
    (∀ x ∈ S.left, ∃ i, P i ⊆ S.left ∧ x ∈ P i) ∧
    (∀ x ∈ S.right, ∃ i, P i ⊆ S.right ∧ x ∈ P i) := by
  have htop (i : ι) := jordanPieceTopology (P i) (hP i)
  have hL := jordanPieceTopology S.left S.leftJordan
  have hR := jordanPieceTopology S.right S.rightJordan
  have halloc (i : ι) : P i ⊆ S.left ∨ P i ⊆ S.right := by
    have hs : interior (P i) ⊆ interior X \ S.cut.arc.carrier := by
      intro x hx
      refine ⟨interior_mono (piece_subset_of_cover hcov i) hx, ?_⟩
      intro h
      have hf := hcut h
      by_cases he : i = j
      · subst j
        exact hf.2 hx
      · exact disjoint_left.mp (interior_disjoint_closed (htop j).2.2.2.1 (hdis he)) hx
          ((htop j).1.isClosed.closure_eq.le (frontier_subset_closure hf))
    rcases IsPreconnected.subset_or_subset isOpen_interior isOpen_interior
      S.disjointInterior (hs.trans (split_interior_cover S)) (htop i).2.2.1.isPreconnected with h | h
    · exact Or.inl ((htop i).2.2.2.1.ge.trans ((closure_mono h).trans hL.2.2.2.1.le))
    · exact Or.inr ((htop i).2.2.2.1.ge.trans ((closure_mono h).trans hR.2.2.2.1.le))
  have hboth (i : ι) : ¬ (P i ⊆ S.left ∧ P i ⊆ S.right) := by
    rintro ⟨ha,hb⟩
    obtain ⟨x,hx⟩ := (htop i).2.1
    exact disjoint_left.mp S.disjointInterior (interior_mono ha hx) (interior_mono hb hx)
  have hcell (A B : Set Plane) (hA : closure (interior A) = A)
      (hB : closure (interior B) = B) (hd : Disjoint (interior A) (interior B))
      (hAB : ∀ i, P i ⊆ A ∨ P i ⊆ B) (hAX : A ⊆ X) :
      ∀ x ∈ A, ∃ i, P i ⊆ A ∧ x ∈ P i := by
    let U : Set Plane := ⋃ i : {i : ι // P i ⊆ A}, P i.val
    have hUc : IsClosed U := isClosed_iUnion_of_finite fun i => (htop i.val).1.isClosed
    have hsub : interior A ⊆ U := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.ge (hAX (interior_subset hx)))
      rcases hAB i with h | h
      · exact mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩
      · exact False.elim (disjoint_left.mp (interior_disjoint_closed hB hd) hx (h hi))
    have hAU : A ⊆ U := hA.ge.trans (closure_minimal hsub hUc)
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hAU hx)
    exact ⟨i.val,i.property,hi⟩
  exact ⟨halloc, hboth,
    hcell S.left S.right hL.2.2.2.1 hR.2.2.2.1 S.disjointInterior halloc
      (subset_union_left.trans S.cover.le),
    hcell S.right S.left hR.2.2.2.1 hL.2.2.2.1 S.disjointInterior.symm
      (fun i => (halloc i).symm) (subset_union_right.trans S.cover.le)⟩

def swapSplit {X : Set Plane} (S : Split X) : Split X :=
  ⟨S.cut, S.right, S.left, S.rightJordan, S.leftJordan,
    (union_comm _ _).trans S.cover, (inter_comm _ _).trans S.meet, S.disjointInterior.symm⟩

/-- The two-piece case, with the requested left/right labels. -/
theorem split_two {X A B : Set Plane} (hX : IsJordanPiece X)
    (hA : IsJordanPiece A) (hB : IsJordanPiece B) (hcov : A ∪ B = X)
    (hdis : Disjoint (interior A) (interior B)) :
    ∃ S : Split X, S.left = A ∧ S.right = B := by
  let P : Bool → Set Plane := fun b => if b then A else B
  have hP (b : Bool) : IsJordanPiece (P b) := by
    cases b
    · exact hB
    · exact hA
  have hc : (⋃ b, P b) = X := by
    rw [← hcov]
    ext x
    simp [P, or_comm]
  have hd : Pairwise fun b c => Disjoint (interior (P b)) (interior (P c)) := by
    intro b c h
    cases b <;> cases c
    · exact False.elim (h rfl)
    · exact hdis.symm
    · exact hdis
    · exact False.elim (h rfl)
  obtain ⟨S, j, hcut⟩ := firstSplit_of_partition hX hP hc hd
  obtain ⟨ha, hn, hl, hr⟩ := split_owners hP hc hd S hcut
  have hcell (C : Set Plane) (h : ∀ x ∈ C, ∃ i, P i ⊆ C ∧ x ∈ P i)
      (hA' : A ⊆ C) (hB' : ¬ B ⊆ C) : C = A := by
    refine subset_antisymm ?_ hA'
    intro x hx
    obtain ⟨i, hi, hxi⟩ := h x hx
    cases i
    · exact False.elim (hB' hi)
    · exact hxi
  have hcell' (C : Set Plane) (h : ∀ x ∈ C, ∃ i, P i ⊆ C ∧ x ∈ P i)
      (hB' : B ⊆ C) (hA' : ¬ A ⊆ C) : C = B := by
    refine subset_antisymm ?_ hB'
    intro x hx
    obtain ⟨i, hi, hxi⟩ := h x hx
    cases i
    · exact hxi
    · exact False.elim (hA' hi)
  rcases ha true with hAL | hAR
  · have hBL : ¬ B ⊆ S.left := by
      intro h
      obtain ⟨x,hx⟩ := (jordanPieceTopology S.right S.rightJordan).2.1
      obtain ⟨i,hi,_⟩ := hr x (interior_subset hx)
      cases i
      · exact hn false ⟨h,hi⟩
      · exact hn true ⟨hAL,hi⟩
    have hBR := (ha false).resolve_left hBL
    exact ⟨S, hcell _ hl hAL hBL, hcell' _ hr hBR (fun h => hn true ⟨hAL,h⟩)⟩
  · have hBR : ¬ B ⊆ S.right := by
      intro h
      obtain ⟨x,hx⟩ := (jordanPieceTopology S.left S.leftJordan).2.1
      obtain ⟨i,hi,_⟩ := hl x (interior_subset hx)
      cases i
      · exact hn false ⟨hi,h⟩
      · exact hn true ⟨hi,hAR⟩
    have hBL := (ha false).resolve_right hBR
    exact ⟨swapSplit S, hcell _ hr hAR hBR,
      hcell' _ hl hBL (fun h => hn true ⟨h,hAR⟩)⟩

private theorem twoCuts_of_labelled_split {X : Set Plane} {P : Fin 3 → Set Plane}
    (hP : ∀ i, IsJordanPiece (P i))
    (hd : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j)))
    (S : Split X) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hl : S.left = P i ∪ P j) (hr : S.right = P k) :
    Nonempty (TwoCuts X P) := by
  obtain ⟨T, hTl, hTr⟩ := split_two S.leftJordan (hP i) (hP j) hl.symm (hd hij)
  have hInj := Schoenflies.injective_three hij hik hjk
  let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective ![i,j,k]
    ⟨hInj, Finite.surjective_of_injective hInj⟩
  refine ⟨⟨S, true, T, e, ?_⟩⟩
  intro l
  fin_cases l
  · exact hTl.symm
  · exact hTr.symm
  · exact hr.symm

/-- The genuine two-cut structure of an arbitrary three-piece Jordan
partition. This constructs both splits and the final-cell permutation. -/
theorem twoCuts_of_partition {X : Set Plane} {P : Fin 3 → Set Plane}
    (hX : IsJordanPiece X) (hP : ∀ i, IsJordanPiece (P i))
    (hcov : (⋃ i, P i) = X)
    (hd : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))) :
    Nonempty (TwoCuts X P) := by
  obtain ⟨S, m, hm⟩ := firstSplit_of_partition hX hP hcov hd
  obtain ⟨ha, hn, hl, hr⟩ := split_owners hP hcov hd S hm
  obtain ⟨x,hx⟩ := (jordanPieceTopology S.left S.leftJordan).2.1
  obtain ⟨y,hy⟩ := (jordanPieceTopology S.right S.rightJordan).2.1
  obtain ⟨i,hi,_⟩ := hl x (interior_subset hx)
  obtain ⟨j,hj,_⟩ := hr y (interior_subset hy)
  have hij : i ≠ j := fun h => hn i ⟨hi,h.symm ▸ hj⟩
  obtain ⟨k, hki, hkj⟩ :=
    (by decide : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j) i j
  have hall : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k :=
    (by decide : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j →
      ∀ l : Fin 3, l = i ∨ l = j ∨ l = k) i j k hij hki hkj
  rcases ha k with hk | hk
  · have hleft : S.left = P i ∪ P k := by
      refine subset_antisymm ?_ (union_subset hi hk)
      intro z hz
      obtain ⟨l,hL,hz'⟩ := hl z hz
      rcases hall l with he | he | he <;> subst l
      · exact Or.inl hz'
      · exact False.elim (hn j ⟨hL,hj⟩)
      · exact Or.inr hz'
    have hright : S.right = P j := by
      refine subset_antisymm ?_ hj
      intro z hz
      obtain ⟨l,hR,hz'⟩ := hr z hz
      rcases hall l with he | he | he <;> subst l
      · exact False.elim (hn i ⟨hi,hR⟩)
      · exact hz'
      · exact False.elim (hn k ⟨hk,hR⟩)
    exact twoCuts_of_labelled_split hP hd S i k j hki.symm hij hkj hleft hright
  · have hright : S.right = P j ∪ P k := by
      refine subset_antisymm ?_ (union_subset hj hk)
      intro z hz
      obtain ⟨l,hR,hz'⟩ := hr z hz
      rcases hall l with he | he | he <;> subst l
      · exact False.elim (hn i ⟨hi,hR⟩)
      · exact Or.inl hz'
      · exact Or.inr hz'
    have hleft : S.left = P i := by
      refine subset_antisymm ?_ hi
      intro z hz
      obtain ⟨l,hL,hz'⟩ := hl z hz
      rcases hall l with he | he | he <;> subst l
      · exact hz'
      · exact False.elim (hn j ⟨hL,hj⟩)
      · exact False.elim (hn k ⟨hL,hk⟩)
    exact twoCuts_of_labelled_split hP hd (swapSplit S) j k i hkj.symm hij.symm hki hright hleft

#print axioms firstSplit_of_partition
#print axioms twoCuts_of_partition

end CurvedDudeney.Alpha
