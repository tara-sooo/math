import CurvedDudeney.ArcGeometry
import CurvedDudeney.Beta.ResidualIntervals

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Beta
open Set

private theorem residualIntervals_disjoint {D : Three} {I : Incidence D} (F : Skeleton I)
    (i : Fin 3) {U V : Set Plane} (hU : U ∈ residualIntervals F i)
    (hV : V ∈ residualIntervals F i) (hne : U ≠ V) : Disjoint U V := by
  apply Set.disjoint_left.mpr
  intro z hzU hzV
  obtain ⟨x, _, hx⟩ := hU
  obtain ⟨y, _, hy⟩ := hV
  rw [hx] at hzU
  rw [hy] at hzV
  exact hne (hx.trans ((connectedComponentIn_eq hzU).trans
    ((connectedComponentIn_eq hzV).symm.trans hy.symm)))

private theorem physical_eq_carrier_of_same_owner {D : Three} (c : Placement)
    {a b : IntrinsicArc D} (ho : a.owner = b.owner)
    (h : arcPhysical c a = arcPhysical c b) : a.arc.carrier = b.arc.carrier := by
  rw [arcPhysical_image, arcPhysical_image, ho] at h
  let f := placementMotion D c b.owner
  have hsub {U V : Set Plane} (he : f '' U = f '' V) : U ⊆ V := by
    intro x hx
    have hxV : f x ∈ f '' V := he ▸ (show f x ∈ f '' U from ⟨x, hx, rfl⟩)
    obtain ⟨y, hy, heq⟩ := hxV
    exact f.injective heq ▸ hy
  exact Subset.antisymm (hsub h) (hsub h.symm)

/-- A finite saturation supplies the exact shared whole-arc partition.
Selected intervals are kept whole, and a complementary arc is indexed
by its actual open connected component. -/
theorem certifiedWholeArcPartition : CertifiedWholeArcPartition := by
  classical
  intro D I J F S hf
  let keys := F.selected.toFinset.image straightKey
  let Straight := {k : Fin 3 × Set Plane // k ∈ keys}
  have hSel (s : Straight) : ∃ a ∈ F.selected, straightKey a = s.val := by
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp s.property
    exact ⟨a, List.mem_toFinset.mp ha, he⟩
  choose selected hselected hkey using hSel
  have hrep (a : IntrinsicArc D) (ha : a ∈ F.selected) :
      ∃ j : Straight, SameArc a (selected j) := by
    let j : Straight := ⟨straightKey a, Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, rfl⟩⟩
    exact ⟨j, (straightKey_eq_iff _ _).mp (hkey j).symm⟩
  let Gap := Σ i : Fin 3, residualIntervals F i
  letI (i : Fin 3) : Fintype (residualIntervals F i) :=
    (residualIntervals_finite J S hf i).fintype
  have hGap (j : Gap) : ∃ a : IntrinsicArc D, a.owner = j.1 ∧ arcOpen a.arc = j.2.val ∧
      ∀ b : Bool, arcEnd a.arc b ∈ residualBarrier F j.1 :=
    residualInterval_actual_arc J S hf j.1 j.2.property
  choose residual howner hopen hend using hGap
  have gapExt {j k : Gap} (ho : j.1 = k.1) (he : j.2.val = k.2.val) : j = k := by
    obtain ⟨i, U⟩ := j
    obtain ⟨l, V⟩ := k
    change i = l at ho
    subst l
    exact congrArg (Sigma.mk i) (Subtype.ext he)
  have hres (j : Gap) :
      Disjoint (arcOpen (residual j).arc) (residualBarrier F (residual j).owner) := by
    rw [hopen, howner]
    apply Set.disjoint_left.mpr
    intro z hz hB
    obtain ⟨x, _, he⟩ := j.2.property
    rw [he] at hz
    exact (connectedComponentIn_subset _ _ hz).2 hB
  have hselBarrier (j : Straight) : (selected j).arc.carrier ⊆
      residualBarrier F (selected j).owner :=
    fun _ hz => Or.inl ⟨selected j, hselected j, rfl, hz⟩
  let Id := Straight ⊕ Gap
  let a : Id → IntrinsicArc D := Sum.elim selected residual
  let isSelected : Id → Bool := Sum.elim (fun _ => true) (fun _ => false)
  have hdis (j k : Id) (hne : j ≠ k) (ho : (a j).owner = (a k).owner) :
      Disjoint (arcOpen (a j).arc) (arcOpen (a k).arc) := by
    cases j with
    | inl j =>
      cases k with
      | inl k =>
        apply maximalStraight_disjoint_open (S.maximal _ (hselected j))
          (S.maximal _ (hselected k)) ho
        intro he
        have hs := (straightKey_eq_iff (selected j) (selected k)).mpr ⟨ho, he⟩
        exact hne (congrArg Sum.inl (Subtype.ext ((hkey j).symm.trans (hs.trans (hkey k)))))
      | inr k =>
        apply Set.disjoint_left.mpr
        intro z hzj hzk
        exact Set.disjoint_left.mp (hres k) hzk (ho ▸ hselBarrier j hzj.1)
    | inr j =>
      cases k with
      | inl k =>
        apply Set.disjoint_left.mpr
        intro z hzj hzk
        exact Set.disjoint_left.mp (hres j) hzj (ho.symm ▸ hselBarrier k hzk.1)
      | inr k =>
        have htag : j.1 = k.1 := (howner j).symm.trans (ho.trans (howner k))
        obtain ⟨i, U⟩ := j
        obtain ⟨l, V⟩ := k
        change i = l at htag
        subst l
        change Disjoint (arcOpen (residual ⟨i, U⟩).arc) (arcOpen (residual ⟨i, V⟩).arc)
        rw [hopen, hopen]
        apply residualIntervals_disjoint F i U.property V.property
        intro h
        have he : U = V := Subtype.ext h
        exact hne (by cases he; rfl)
  have hcover (i : Fin 3) (x : Plane) (hx : x ∈ frontier (D.pieces i)) :
      ∃ j : Id, (a j).owner = i ∧ x ∈ (a j).arc.carrier := by
    rcases residualIntervals_cover J S hf i hx with ⟨b, hb, ho, hxB⟩ | ⟨U, hU, hxU⟩
    · obtain ⟨j, hj⟩ := hrep b hb
      exact ⟨.inl j, hj.1.symm.trans ho, hj.2 ▸ hxB⟩
    · let j : Gap := ⟨i, ⟨U, hU⟩⟩
      have he : (residual j).arc.carrier = closure U := by
        rw [← closure_arcOpen, hopen]
      exact ⟨.inr j, howner j, he.symm ▸ hxU⟩
  have hmate (j : Gap) (c : Placement) :
      ∃! k : Gap, (residual k).owner ≠ (residual j).owner ∧
        arcPhysical c (residual k) = arcPhysical c (residual j) := by
    obtain ⟨b, hbo, hbe, hbad, hends⟩ := residual_interval_match J S (residual j) c
      (hres j) (fun e => (howner j).symm ▸ hend j e)
    obtain ⟨z, hz⟩ := (Alpha.arc_upstream b.arc).nonempty_diff
    have hzC : z ∈ frontier (D.pieces b.owner) \ residualBarrier F b.owner :=
      ⟨b.boundary hz.1, fun h => Set.disjoint_left.mp hbad hz h⟩
    have hU : arcOpen b.arc ∈ residualIntervals F b.owner :=
      ⟨z, hzC, arcOpen_is_component (Alpha.jordanPieceTopology _ (D.jordan b.owner)).2.2.2.2
        b.arc b.boundary (hends false) (hends true) hbad hz⟩
    let k : Gap := ⟨b.owner, ⟨arcOpen b.arc, hU⟩⟩
    have he : (residual k).arc.carrier = b.arc.carrier := by
      rw [← closure_arcOpen (residual k).arc, ← closure_arcOpen b.arc, hopen k]
    have hkEq : arcPhysical c (residual k) = arcPhysical c (residual j) :=
      (arcPhysical_eq_of_same (c := c) ⟨howner k, he⟩).trans hbe
    have hkne : (residual k).owner ≠ (residual j).owner := fun h => hbo ((howner k).symm.trans h)
    refine ⟨k, ⟨hkne, hkEq⟩, ?_⟩
    intro l hl
    have hown := residual_match_unique_owner J S c (residual j) (residual l) (residual k)
      (hres j) (hres l) (hres k) hl.1 hkne hl.2 hkEq
    have hKey : l.1 = k.1 := (howner l).symm.trans (hown.trans (howner k))
    have hcarrier := physical_eq_carrier_of_same_owner c hown (hl.2.trans hkEq.symm)
    have hopenEq := arcOpen_eq_of_carrier_eq _ _ hcarrier
    rw [hopen l, hopen k] at hopenEq
    exact gapExt hKey hopenEq
  let e := Fintype.equivFin Id
  refine ⟨⟨Fintype.card Id, fun j => a (e.symm j), fun j => isSelected (e.symm j),
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro b
    constructor
    · rintro ⟨d, hd, hbd⟩
      obtain ⟨j, hj⟩ := hrep d hd
      refine ⟨e (.inl j), ?_⟩
      rw [Equiv.symm_apply_apply]
      exact ⟨rfl, hbd.1.trans hj.1, hbd.2.trans hj.2⟩
    · rintro ⟨j, hsel, hb⟩
      cases h : e.symm j with
      | inl k =>
        rw [h] at hb
        exact ⟨selected k, hselected k, hb⟩
      | inr j => simp [h, isSelected] at hsel
  · intro i
    ext x
    constructor
    · rintro ⟨j, ho, hx⟩
      exact ho ▸ (a (e.symm j)).boundary hx
    · intro hx
      obtain ⟨j, hj⟩ := hcover i x hx
      exact ⟨e j, by simpa only [Equiv.symm_apply_apply] using hj⟩
  · intro j k hne ho
    let A := a (e.symm j)
    let B := a (e.symm k)
    have hC := (Alpha.jordanPieceTopology _ (D.jordan A.owner)).2.2.2.2
    exact arcOpen_disjoint_carrier_of_disjoint_open hC A.arc B.arc A.boundary
      (ho.symm ▸ B.boundary) (hdis (e.symm j) (e.symm k)
        (fun he => hne (e.symm.injective he)) ho)
  · intro j hj p ho hp
    cases h : e.symm j with
    | inl k => simp [h, isSelected] at hj
    | inr k =>
      rw [h] at ho hp
      have hB : p.point ∉ residualBarrier F p.owner := by
        rw [ho]
        exact fun hb => Set.disjoint_left.mp (hres k) hp hb
      exact ⟨fun h => hB ((residualBarrier_mem_point F p).mpr (Or.inl h)),
        fun h => hB ((residualBarrier_mem_point F p).mpr (Or.inr h))⟩
  · intro j t hj
    cases h : e.symm j with
    | inl k => simp [h, isSelected] at hj
    | inr k =>
      let p : IntrinsicPoint D :=
        ⟨(residual k).owner, arcEnd (residual k).arc t,
          (residual k).boundary (arcEnd_mem (residual k).arc t)⟩
      have hB : p.point ∈ residualBarrier F p.owner := by
        change arcEnd (residual k).arc t ∈ residualBarrier F (residual k).owner
        rw [howner k]
        exact hend k t
      exact ⟨p, rfl, rfl, ((residualBarrier_mem_point F p).mp hB).symm⟩
  · intro c j hj
    cases h : e.symm j with
    | inl k => simp [h, isSelected] at hj
    | inr k =>
      obtain ⟨l, hl, huniq⟩ := hmate k c
      refine ⟨e (.inr l), ?_, ?_⟩
      · have hl' : isSelected (.inr l) = false ∧
            (a (.inr l)).owner ≠ (a (.inr k)).owner ∧
              arcPhysical c (a (.inr l)) = arcPhysical c (a (.inr k)) := ⟨rfl, hl⟩
        simpa only [Equiv.symm_apply_apply] using hl'
      · intro j' hj'
        cases he : e.symm j' with
        | inl l' => simp [he, isSelected] at hj'
        | inr l' =>
          have hl' : (residual l').owner ≠ (residual k).owner ∧
              arcPhysical c (residual l') = arcPhysical c (residual k) := by
            rw [he] at hj'
            exact hj'.2
          apply e.symm.injective
          rw [he, huniq l' hl', Equiv.symm_apply_apply]

end CurvedDudeney.Beta
