import CurvedJ3.SelectedMatch

/-! # Charging actual through-states to genuine interior triple sites

The point map is injective even before length selection; hence selecting
any finite length pool never increases this local charge. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Straight
open Set CurvedDudeney Function
open scoped Classical

theorem Through.mem {A : Set Plane} {x : Plane} (h : Through A x) : x ∈ A := by
  obtain ⟨_,_,_,hs,hx,_,_⟩ := h
  exact hs hx

/-- If one maximal carrier passes through x, no *other* maximal carrier
can even end at x. We use the actual ambient Jordan subarc chart. -/
theorem unique_maximal_of_through {C A B : Set Plane} (hC : IsJordanCurve C)
    (ha : MaximalIn C A) (hb : MaximalIn C B) {x : Plane} (hxa : Through A x)
    (hxb : x ∈ B) : A = B := by
  obtain ⟨p,q,hpq,hseg,hx,hxp,hxq⟩ := hxa
  let a := Beta.segmentArc p q hpq
  have he : a.carrier = segment ℝ p q := Beta.segmentArc_carrier _ _ _
  obtain ⟨U,hU,hrel⟩ := arcOpen_in_curve a hC (he.le.trans (hseg.trans ha.2.1))
  have hxop : x ∈ Beta.arcOpen a := by
    refine ⟨he.ge hx,?_⟩
    rw [show a.start = p from Beta.segmentArc_start _ _ _,show a.finish = q from Beta.segmentArc_finish _ _ _]
    simpa only [mem_insert_iff,mem_singleton_iff,not_or] using And.intro hxp hxq
  obtain ⟨u,v,huv,hh⟩ := hb.1
  have hmore : ∃ z ∈ B, x ≠ z := by
    by_cases H : x = u
    · exact ⟨v,hh.ge (right_mem_segment _ _ _),H ▸ huv⟩
    · exact ⟨u,hh.ge (left_mem_segment _ _ _),H⟩
  obtain ⟨z,hz,hxz⟩ := hmore
  obtain ⟨t,ht,hsub⟩ := Beta.short_segment U hU x z (hrel.ge hxop).2 hxz
  have ht' := hsub (right_mem_segment ℝ x t)
  have htB := hb.convex.segment_subset hxb hz ht'.1
  exact ha.eq_of_shared (curve_compact hC) hb ht (hseg hx)
    (hseg (he.le (hrel.le ⟨hb.2.1 htB,ht'.2⟩).1)) hxb htB

theorem no_through_rim_root {X : Set Plane} {P : Fin 3 → Set Plane} (h : Physical.Partition X P)
    (hc : Convex ℝ X) (T : TwoCuts X P) {x : Plane} (hx : x ∈ Physical.rimSites T)
    (i : Fin 3) : ¬ Through (frontier (P i)) x := by
  intro H
  obtain ⟨hr,hn⟩ := (Physical.mem_rimSites h T x).mp hx
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hn
  by_cases hi : a = i
  · exact no_through_rim_contact h hc hr (fun h' => hab (hi.trans h'))
      (Physical.mem_owners.mp hb) H
  · exact no_through_rim_contact h hc hr (Ne.symm hi) (Physical.mem_owners.mp ha) H

def SingularState {X : Set Plane} {P : Fin 3 → Set Plane} (T : TwoCuts X P) :=
  {u : Plane × Fin 3 × Set Plane // u.1 ∈ Physical.sites T ∧
    MaximalIn (frontier (P u.2.1)) u.2.2 ∧ Through u.2.2 u.1}

/-- No cardinality upper bound on B is postulated. The actual state, including
its owner and geometrical maximal carrier, injects into the actual interior
multisite *at that same point*. -/
def singularSiteEmbedding {X : Set Plane} {P : Fin 3 → Set Plane}
    (h : Physical.Partition X P) (hc : Convex ℝ X) (T : TwoCuts X P) :
    SingularState T ↪ ↥(Physical.innerSites T) := by
  have interior_site (u : SingularState T) : u.1.1 ∈ Physical.innerSites T := by
    rcases Finset.mem_union.mp u.2.1 with hr | hi
    · exact (no_through_rim_root h hc T hr u.1.2.1 (u.2.2.2.mono u.2.2.1.2.1)).elim
    · exact hi
  let f : SingularState T → ↥(Physical.innerSites T) := fun u => ⟨u.1.1,interior_site u⟩
  refine ⟨f,?_⟩
  rintro ⟨⟨x,i,A⟩,hx,ha,hta⟩ ⟨⟨y,j,B⟩,hy,hb,htb⟩ he
  have hxy : x = y := congrArg Subtype.val he
  subst y
  have hi := interior_site ⟨⟨x,i,A⟩,hx,ha,hta⟩
  have hown := ((Physical.mem_innerSites h T x).mp hi).2
  have hall : Physical.owners P x = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa only [Fintype.card_fin] using hown)
  have all (l : Fin 3) : x ∈ P l := Physical.mem_owners.mp (hall.ge (Finset.mem_univ l))
  have hij : i = j := by
    by_contra hne
    obtain ⟨l,hil,hjl⟩ := (by decide : ∀ i j : Fin 3, i ≠ j →
      ∃ l : Fin 3, i ≠ l ∧ j ≠ l) i j hne
    exact no_two_through_with_third h hne hil hjl (all l) (hta.mono ha.2.1) (htb.mono hb.2.1)
  subst j
  have hab := unique_maximal_of_through (Alpha.jordanPieceTopology _ (h.jordan i)).2.2.2.2 ha hb hta htb.mem
  change A = B at hab
  subst B
  rfl

theorem singular_states_finite {X : Set Plane} {P : Fin 3 → Set Plane}
    (h : Physical.Partition X P) (hc : Convex ℝ X) (T : TwoCuts X P) : Finite (SingularState T) :=
  Finite.of_injective _ (singularSiteEmbedding h hc T).injective

@[simp] theorem singularSiteEmbedding_point {X : Set Plane} {P : Fin 3 → Set Plane}
    (h : Physical.Partition X P) (hc : Convex ℝ X) (T : TwoCuts X P) (u : SingularState T) :
    ((singularSiteEmbedding h hc T u : ↥(Physical.innerSites T)) : Plane) = u.1.1 := rfl

#print axioms singularSiteEmbedding
#print axioms singular_states_finite
end RegularPolygonJordan.Straight
