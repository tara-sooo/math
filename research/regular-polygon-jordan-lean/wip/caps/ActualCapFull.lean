import RegularJordan.ActualCapGaps

/-! # Full physical cap records and the true refined exterior vertices

The finite removed middles are deliberately smaller than these intervals.
Only a description of the actual polygon rim by its genuine sides is
used for fullness; no complete return or cap partition premise is added.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function MiddleSlots
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

theorem limits (B : Band d) : ∃ a c : ℝ, a < c ∧ B.1.1 = Ioo a c := by
  obtain ⟨_,a,c,h,he,_⟩ := record_ends d B.1
  exact ⟨a,c,h,he⟩

def low (B : Band d) := (limits B).choose
def high (B : Band d) := (limits B).choose_spec.choose
theorem limits_spec (B : Band d) : low B < high B ∧ B.1.1 = Ioo (low B) (high B) :=
  (limits B).choose_spec.choose_spec
theorem strict_trim (B : Band d) : low B < B.lo ∧ B.lo < B.hi ∧ B.hi < high B := by
  have hl := (limits_spec B).2.le (B.trim.2 (left_mem_Icc.mpr B.trim.1.le))
  have hr := (limits_spec B).2.le (B.trim.2 (right_mem_Icc.mpr B.trim.1.le))
  exact ⟨hl.1,B.trim.1,hr.2⟩

def fullOpen (z : Port d b) := CapPort.point z.1 '' z.1.1.1.1
def fullClosed (z : Port d b) := CapPort.point z.1 '' Icc (low z.1.1) (high z.1.1)
def head (z : Port d b) := CapPort.point z.1 (low z.1.1)
def foot (z : Port d b) := CapPort.point z.1 (high z.1.1)
def refined (d : System D) (b : Bool) := rim d b \ ⋃ z : Port d b, fullOpen z

theorem proper (z : Port d b) : head z ≠ foot z :=
  (z.1.1.route.point_isometry _).injective.ne (limits_spec _).1.ne

theorem full_arc (z : Port d b) : Schoenflies.IsArcBetween (fullClosed z) (head z) (foot z) := by
  rw [fullClosed,CapPort.point_segment z.1 (limits_spec _).1.le]
  exact Schoenflies.isArcBetween_segment (proper z)

theorem full_trim (z : Port d b) : fullOpen z = fullClosed z \ {head z,foot z} := by
  let f := CapPort.point z.1
  have inj : Injective f := (z.1.1.route.point_isometry _).injective
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    have h := (limits_spec z.1.1).2.le ht
    exact ⟨⟨t,⟨h.1.le,h.2.le⟩,rfl⟩,fun e => e.elim (fun eq => h.1.ne' (inj eq))
      (fun eq => h.2.ne (inj eq))⟩
  · rintro ⟨⟨t,ht,rfl⟩,hn⟩
    refine ⟨t,(limits_spec _).2.ge ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,rfl⟩
    · exact fun e => hn (Or.inl (congrArg f e.symm))
    · exact fun e => hn (Or.inr (congrArg f e))

theorem closed_full (z : Port d b) : IsClosed (fullClosed z) := (full_arc z).isArc.isClosed
theorem closure_full (z : Port d b) : closure (fullOpen z) = fullClosed z := by
  apply subset_antisymm (closure_minimal ((full_trim z).le.trans sdiff_subset) (closed_full z))
  rintro _ ⟨t,ht,rfl⟩
  have hc : t ∈ closure z.1.1.1.1 := by
    rw [(limits_spec _).2,closure_Ioo (limits_spec _).1.ne]
    exact ht
  exact mem_closure_image (z.1.1.route.point_isometry _).continuous.continuousAt hc

theorem full_rim (z : Port d b) : fullClosed z ⊆ rim d b := by
  rw [← closure_full]
  apply closure_minimal _ isClosed_frontier
  rintro _ ⟨t,ht,rfl⟩
  exact (congrArg (fun k => rim d k) z.2).le (CapPort.in_rim z.1 ht)

theorem full_sep (z w : Port d b) (hne : z ≠ w) : Disjoint (fullOpen z) (fullClosed w) := by
  obtain ⟨a,ha,hl,hr⟩ := Delta.arc_from_upstream (full_arc z)
  have ho : Beta.arcOpen a = fullOpen z := by rw [full_trim,Beta.arcOpen,ha,hl,hr]
  obtain ⟨U,hU,h⟩ := Straight.arcOpen_in_curve a (rim_jordan d b) (ha ▸ full_rim z)
  rw [ho] at h
  apply disjoint_left.mpr
  intro x hx hxw
  have hc : x ∈ closure (fullOpen w) := (closure_full w).ge hxw
  obtain ⟨y,yU,yw⟩ := mem_closure_iff.mp hc U hU (h.ge hx).2
  have yr := full_rim w (subset_closure.trans (closure_full w).le yw)
  obtain ⟨s,hs,es⟩ := h.le ⟨yr,yU⟩
  obtain ⟨t,ht,et⟩ := yw
  exact hne (Subtype.ext (CapPort.identify hs ht (z.2.trans w.2.symm) (es.trans et.symm)).1)

def cutPoints (d : System D) (b : Bool) : Set Plane :=
  {x | ∃ u : Dynamics.State d, u.1.1=b ∧ u.1.2.2=x ∧ encode d u ∈ rQ d}

theorem cuts_finite (d : System D) (b : Bool) : (cutPoints d b).Finite := by
  apply (((rQ_finite d).preimage (encode_injective d).injOn).image (fun u : Dynamics.State d => u.1.2.2)).subset
  rintro _ ⟨u,_,rfl,h⟩
  exact ⟨u,h,rfl⟩

theorem good_point (u : Dynamics.State d) (h : encode d u ∈ good d) :
    ∃ z : Port d u.1.1, u.1.2.2 ∈ fullOpen z := by
  let A : Record d := ⟨connectedComponentIn (good d) (encode d u),encode d u,h,rfl⟩
  obtain ⟨v,hv⟩ := (CapPort.record_bijective d).surjective A
  have hu : encode d u ∈ (CapPort.recAt v).1 := hv ▸ mem_connectedComponentIn h
  obtain ⟨t,ht,et⟩ := (CapPort.code_image v).ge hu
  obtain ⟨a,ea,ha,hp,_,_⟩ := CapPort.state v ht
  have eq := encode_injective d (ea.trans et)
  subst a
  exact ⟨⟨v,ha.symm⟩,t,ht,hp.symm⟩

def Sides (d : System D) (m : Bool → Finset Plane) (b : Bool) : Prop :=
  ∀ x ∈ rim d b, ∃ p ∈ m b, ∃ q ∈ m b, p≠q ∧ segment ℝ p q ⊆ rim d b ∧ x∈segment ℝ p q

theorem off_marks {m : Bool → Finset Plane} (hm : Retains d m) (sides : Sides d m b)
    {x : Plane} (hx : x ∈ rim d b) (hn : x ∉ Physical.sites (d.cuts b) ∪ m b)
    (hq : x ∉ cutPoints d b) : ∃ z : Port d b, x ∈ fullOpen z := by
  obtain ⟨l,hl,r,hr,ne,sub,hx'⟩ := sides x hx
  obtain ⟨i,A,hA,hL,_,ht⟩ := full_rim_side d b m hm ne hl hr sub hx'
  let u : Dynamics.State d := ⟨(b,i,x),A,hA,hL,ht hn⟩
  have g : encode d u ∈ good d := ⟨(encode_E d u).mpr hx,fun he => hq ⟨u,rfl,rfl,he⟩⟩
  exact good_point u g

/-- Filling a genuine segment after removal of any finite set uses only
the density of the complement in its real affine parameter. -/
theorem segment_fill {p q : Plane} (hne : p ≠ q) {A H : Set Plane} (hA : A.Finite)
    (hH : IsClosed H) (hc : ∀ x ∈ segment ℝ p q, x ∉ A → x ∈ H) : segment ℝ p q ⊆ H := by
  let f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p q
  have cf : Continuous f := AffineMap.lineMap_continuous
  have bd : (f ⁻¹' A).Finite := hA.preimage (AffineMap.lineMap_injective ℝ hne).injOn
  have den : Dense ((f ⁻¹' A)ᶜ) := by rw [compl_eq_univ_sdiff]; exact dense_univ.sdiff_finite bd
  have sub : Ioo (0:ℝ) 1 ∩ (f ⁻¹' A)ᶜ ⊆ f ⁻¹' H := by
    intro t ht
    exact hc _ (by rw [segment_eq_image_lineMap]; exact ⟨t,⟨ht.1.1.le,ht.1.2.le⟩,rfl⟩) ht.2
  have hclosed := hH.preimage cf
  have openSub : Ioo (0:ℝ) 1 ⊆ f ⁻¹' H :=
    (den.open_subset_closure_inter isOpen_Ioo).trans (closure_minimal sub hclosed)
  have all := closure_minimal openSub hclosed
  rw [closure_Ioo zero_ne_one] at all
  rw [segment_eq_image_lineMap]
  exact image_subset_iff.mpr all

/-- The full closed records, not just the shorter trimmed middles,
cover the genuine polygon rim, including true corners and added cuts. -/
theorem full_cover {m : Bool → Finset Plane} (hm : Retains d m) (sides : Sides d m b) :
    (⋃ z : Port d b, fullClosed z) = rim d b := by
  let bad : Set Plane := ↑(Physical.sites (d.cuts b) ∪ m b) ∪ cutPoints d b
  have hf : bad.Finite := (Finset.finite_toSet _).union (cuts_finite d b)
  have closed := isClosed_iUnion_of_finite (fun z : Port d b => closed_full z)
  refine subset_antisymm (iUnion_subset fun z => full_rim z) ?_
  intro x hx
  obtain ⟨a,_,c,_,hne,sub,mem⟩ := sides x hx
  apply segment_fill hne hf closed _ mem
  intro y hy hn
  obtain ⟨v,hv⟩ := off_marks hm sides (sub hy) (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))
  exact mem_iUnion.mpr ⟨v,(full_trim v).le hv |>.1⟩

theorem ports_exist {m : Bool → Finset Plane} (hm : Retains d m) (sides : Sides d m b) :
    Nonempty (Port d b) := by
  have h := (Alpha.jordanCurve_iff_upstream.mp (rim_jordan d b)).isConnected.nonempty
  obtain ⟨x,hx⟩ := h
  obtain ⟨v,_⟩ := mem_iUnion.mp ((full_cover hm sides).ge hx)
  exact ⟨v⟩

/-- Classification at the original, untrimmed ends. When the marks are
the strictly extreme polygon corners, they and only they, true rim roots
and physical added cuts comprise the refined vertices. -/
theorem refined_iff {m : Bool → Finset Plane} (hm : Retains d m) (sides : Sides d m b)
    (extreme : ∀ z ∈ m b, z ∈ (Dynamics.host X Y b).extremePoints ℝ)
    {x : Plane} (hx : x ∈ rim d b) :
    x ∈ refined d b ↔ x ∈ Physical.rimSites (d.cuts b) ∨ x ∈ m b ∨ x ∈ cutPoints d b := by
  constructor
  · intro h
    by_contra! hn
    have ns : x ∉ Physical.sites (d.cuts b) ∪ m b := by
      rintro he
      rcases Finset.mem_union.mp he with ho|hv
      · rcases Finset.mem_union.mp ho with hr|hi
        · exact hn.1 hr
        · exact hx.2 ((Physical.mem_innerSites (partition D b) _ _).mp hi).1
      · exact hn.2.1 hv
    obtain ⟨v,hv⟩ := off_marks hm sides hx ns hn.2.2
    exact h.2 (mem_iUnion.mpr ⟨v,hv⟩)
  · intro h
    refine ⟨hx,?_⟩
    rintro ho
    obtain ⟨v,t,ht,et⟩ := mem_iUnion.mp ho
    obtain ⟨u,eu,hb,hp,he,_⟩ := CapPort.state v.1 ht
    have ub := hb.trans v.2
    have ux := hp.trans et
    rcases h with root|corner|cut
    · apply disjoint_left.mp (terminal_disjoint d) he
      change u.1.2.2 ∈ Physical.sites (d.cuts u.1.1)
      rw [ub,ux]
      exact Finset.mem_union_left _ root
    · obtain ⟨A,hA,_,hT⟩ := u.2
      have sub : A ⊆ Dynamics.host X Y u.1.1 := hA.2.1.trans
        (frontier_subset_closure.trans (((partition D _).closed _).closure_eq.le.trans ((partition D _).subset_host _)))
      exact Straight.through_not_extreme sub hT (by rw [ub,ux]; exact extreme _ corner)
    · obtain ⟨a,ab,ax,aq⟩ := cut
      have eq := CapPort.exterior_injective he (ub.trans ab.symm) (ux.trans ax.symm)
      subst a
      obtain ⟨r,_,er⟩ := (CapPort.recAt v.1).2
      have good' := connectedComponentIn_subset _ _ (er.ge ((CapPort.code_image v.1).le ⟨t,ht,rfl⟩))
      exact good'.2 (eu ▸ aq)

#print axioms full_cover
#print axioms full_sep
#print axioms refined_iff
end RegularJordan.ActualSlots.Cap
