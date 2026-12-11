import CurvedDudeney.Beta.MarkedSupport

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Beta
open Set Alpha

def FaceSupported {D : Three} {I : Incidence D} {c : Placement} {x : Plane}
    (F : Skeleton I) (L : ActualFlagLink D c x) (f : IncidentFace D c x) : Prop :=
  FlagSupported F L (f,false) ∧ FlagSupported F L (f,true)

private theorem faceSupported_of_flags {D : Three} {I : Incidence D} {F : Skeleton I}
    {c : Placement} {x : Plane} {L : ActualFlagLink D c x}
    {f : IncidentFace D c x} {a b : FaceFlag D c x}
    (ha : a.1 = f) (hb : b.1 = f) (hne : a ≠ b)
    (hsa : FlagSupported F L a) (hsb : FlagSupported F L b) :
    FaceSupported F L f := by
  rcases a with ⟨fa,ba⟩
  rcases b with ⟨fb,bb⟩
  change fa = f at ha
  change fb = f at hb
  subst fa
  subst fb
  cases ba <;> cases bb
  · exact (hne rfl).elim
  · exact ⟨hsa,hsb⟩
  · exact ⟨hsb,hsa⟩
  · exact (hne rfl).elim

private theorem owner_cases {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l : Fin 3) :
    l = i ∨ l = j ∨ l = k := by
  classical
  have h : ({i,j,k} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hij,hik,hjk]
  have hl : l ∈ ({i,j,k} : Finset (Fin 3)) := by rw [h]; exact Finset.mem_univ _
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hl

/-- At a triple, a real face supported on both germs reaches both of
the other owners, whether or not the exterior is incident. -/
private theorem FaceSupported.reaches {D : Three} {I : Incidence D} {F : Skeleton I}
    {c : Placement} {x : Plane} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (T : TwoCuts (outerRegion c) (D.placed c)) (L : ActualFlagLink D c x)
    {f g h : IncidentFace D c x} {i j k : Fin 3}
    (hi : f.val = some i) (hj : g.val = some j) (hk : h.val = some k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hs : FaceSupported F L f) :
    ∃ a : FaceFlag D c x, a.1 = f ∧ (L.partner a).1 = h ∧
      FlagSupported F L (L.partner a) := by
  have own : i ∈ actualOwners D c x := by
    have hh := f.property
    rw [hi] at hh
    exact hh
  have existsNeighbor (b : Bool) :
      ((L.partner (f,b)).1 = g ∨ (L.partner (f,b)).1 = h) ∧
      FlagSupported F L (L.partner (f,b)) := by
    have hb : FlagSupported F L (f,b) := by
      cases b
      · exact hs.1
      · exact hs.2
    have hp := FlagSupported.partner J S T L (f,b) hb
    refine ⟨?_, hp⟩
    obtain ⟨l,hl,_⟩ := hp
    rcases owner_cases hij hik hjk l with rfl | rfl | rfl
    · exact (L.otherFace (f,b) (Subtype.ext (hl.trans hi.symm))).elim
    · exact Or.inl (Subtype.ext (hl.trans hj.symm))
    · exact Or.inr (Subtype.ext (hl.trans hk.symm))
  obtain ⟨hn0,hs0⟩ := existsNeighbor false
  obtain ⟨hn1,hs1⟩ := existsNeighbor true
  rcases hn0 with hn0 | hn0
  · rcases hn1 with hn1 | hn1
    · have all := L.same_neighbor_faces_only_two
        (actualFlagLink_connected T ⟨i,own⟩ L) f g hn0 hn1
      rcases all h with he | he
      · exact (hik (Option.some.inj (hi.symm.trans ((congrArg Subtype.val he).symm.trans hk)))).elim
      · exact (hjk (Option.some.inj (hj.symm.trans ((congrArg Subtype.val he).symm.trans hk)))).elim
    · exact ⟨(f,true),rfl,hn1,hs1⟩
  · exact ⟨(f,false),rfl,hn0,hs0⟩

theorem third_face_supported {D : Three} {I : Incidence D} {F : Skeleton I}
    {c : Placement} {x : Plane} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (T : TwoCuts (outerRegion c) (D.placed c)) (L : ActualFlagLink D c x)
    {f g h : IncidentFace D c x} {i j k : Fin 3}
    (hi : f.val = some i) (hj : g.val = some j) (hk : h.val = some k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hs : FaceSupported F L f) (ht : FaceSupported F L g) :
    FaceSupported F L h := by
  obtain ⟨a,ha,hap,hsa⟩ := FaceSupported.reaches J S T L hi hj hk hij hik hjk hs
  obtain ⟨b,hb,hbp,hsb⟩ := FaceSupported.reaches J S T L hj hi hk hij.symm hjk hik ht
  apply faceSupported_of_flags hap hbp _ hsa hsb
  intro he
  have he' : f = g := ha.symm.trans ((congrArg Prod.fst (L.involutive.injective he)).trans hb)
  exact hij (Option.some.inj (hi.symm.trans ((congrArg Subtype.val he').trans hj)))

/-- If both half-branches at each real face were supported, the partner
of an exterior flag would bring that support onto the exterior. -/
theorem no_exterior_of_all_faces_supported {D : Three} {I : Incidence D} {F : Skeleton I}
    {c : Placement} {x : Plane} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (T : TwoCuts (outerRegion c) (D.placed c)) (L : ActualFlagLink D c x)
    (hs : ∀ f : IncidentFace D c x, f.val ≠ none → FaceSupported F L f) :
    x ∉ frontier (outerRegion c) := by
  intro he
  let a : FaceFlag D c x := (⟨none,he⟩,false)
  have hp : (L.partner a).1.val ≠ none := by
    intro h
    exact L.otherFace a (Subtype.ext h)
  have hf := hs (L.partner a).1 hp
  have hsp : FlagSupported F L (L.partner a) := by
    cases hb : (L.partner a).2
    · have h : L.partner a = ((L.partner a).1,false) := Prod.ext rfl hb
      rw [h]
      exact hf.1
    · have h : L.partner a = ((L.partner a).1,true) := Prod.ext rfl hb
      rw [h]
      exact hf.2
  have hsa := FlagSupported.partner J S T L (L.partner a) hsp
  rw [L.involutive] at hsa
  obtain ⟨i,hi,_⟩ := hsa
  change (none : LinkFace) = some i at hi
  cases hi

/-- Positive support contributions at a triple have size one or three.
Three occurs only at an interior triple. -/
theorem supported_owners_odd {D : Three} {I : Incidence D} {F : Skeleton I}
    {c : Placement} {x : Plane} (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    (T : TwoCuts (outerRegion c) (D.placed c)) (L : ActualFlagLink D c x)
    (P : Finset (Fin 3)) (hc : (actualOwners D c x).card = 3)
    (hexact : ∀ (f : IncidentFace D c x) (i : Fin 3), f.val = some i →
      (i ∈ P ↔ FaceSupported F L f))
    (hpos : P.Nonempty) :
    P.card = 1 ∨ (P.card = 3 ∧ x ∉ frontier (outerRegion c)) := by
  classical
  by_cases h₁ : P.card = 1
  · exact Or.inl h₁
  · right
    have htwo : 1 < P.card := by
      have := Finset.card_pos.mpr hpos
      omega
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp htwo
    have allOwn : actualOwners D c x = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simp [hc]
    have own (l : Fin 3) : l ∈ actualOwners D c x := by rw [allOwn]; exact Finset.mem_univ _
    let f : IncidentFace D c x := ⟨some i, own i⟩
    let g : IncidentFace D c x := ⟨some j, own j⟩
    have hmain : ∀ k : Fin 3, k ∈ P := by
      intro k
      by_cases hik : i = k
      · rwa [← hik]
      by_cases hjk : j = k
      · rwa [← hjk]
      let h : IncidentFace D c x := ⟨some k,own k⟩
      apply (hexact h k rfl).mpr
      exact third_face_supported J S T L (f := f) (g := g) (h := h)
        rfl rfl rfl hij hik hjk ((hexact f i rfl).mp hi) ((hexact g j rfl).mp hj)
    constructor
    · have he : P = Finset.univ := Finset.eq_univ_of_forall hmain
      simp [he]
    · apply no_exterior_of_all_faces_supported J S T L
      intro h hh
      cases ht : h.val with
      | none => exact (hh ht).elim
      | some k => exact (hexact h k ht).mp (hmain k)

end CurvedDudeney.Beta
