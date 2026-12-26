import RegularJordan.ActualCapGaps
import RegularJordan.HostCorners
import CurvedJ3.RealStarArms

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

/-! # One true refined vertex per actual residual cap gap

The two closed wings of a full return are transported to the physical
rim. Wings of different records can meet only at their true untrimmed
ends. A connected gap therefore contains exactly one such end, while
its two trimmed flags stay in its own global component.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function MiddleSlots
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

abbrev WingIndex (d : System D) (b : Bool) := Port d b × Bool
def wingDom (B : Band d) (e : Bool) := if e then Icc B.hi (high B) else Icc (low B) B.lo
def trueTime (B : Band d) (e : Bool) := if e then high B else low B
def wing (a : WingIndex d b) := CapPort.point a.1.1 '' wingDom a.1.1.1 a.2
def center (a : WingIndex d b) := CapPort.point a.1.1 (trueTime a.1.1.1 a.2)

theorem wing_bounds (B : Band d) {e : Bool} {t : ℝ} (ht : t ∈ wingDom B e) :
    t ∈ Icc (low B) (high B) ∧ t ∉ Ioo B.lo B.hi ∧
      (t ∉ B.1.1 → t = trueTime B e) := by
  obtain ⟨hl,hm,hr⟩ := strict_trim B
  cases e
  · change low B ≤ t ∧ t ≤ B.lo at ht
    refine ⟨⟨ht.1,ht.2.trans (hm.le.trans hr.le)⟩,fun h => (not_lt.mpr ht.2) h.1,?_⟩
    intro h
    apply le_antisymm _ ht.1
    by_contra! hh
    exact h ((limits_spec B).2.ge ⟨hh,ht.2.trans_lt (hm.trans hr)⟩)
  · change B.hi ≤ t ∧ t ≤ high B at ht
    refine ⟨⟨(hl.le.trans hm.le).trans ht.1,ht.2⟩,fun h => (not_lt.mpr ht.1) h.2,?_⟩
    intro h
    apply le_antisymm ht.2
    by_contra! hh
    exact h ((limits_spec B).2.ge ⟨(hl.trans hm).trans_le ht.1,hh⟩)

theorem center_mem (a : WingIndex d b) : center a ∈ wing a := by
  refine ⟨_,?_,rfl⟩
  obtain ⟨z,e⟩ := a
  rcases strict_trim z.1.1 with ⟨hl,_,hr⟩
  cases e
  · exact left_mem_Icc.mpr hl.le
  · exact right_mem_Icc.mpr hr.le

theorem wing_closed (a : WingIndex d b) : IsClosed (wing a) := by
  obtain ⟨z,e⟩ := a
  cases e <;> exact (isCompact_Icc.image (z.1.1.route.point_isometry _).continuous).isClosed
theorem wing_connected (a : WingIndex d b) : IsPreconnected (wing a) := by
  obtain ⟨z,e⟩ := a
  cases e <;> exact isPreconnected_Icc.image _ (z.1.1.route.point_isometry _).continuous.continuousOn

theorem wing_sub_full (a : WingIndex d b) : wing a ⊆ fullClosed a.1 := by
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨t,(wing_bounds _ ht).1,rfl⟩

theorem vertex_if_not_open (a : WingIndex d b) {x : Plane} (hx : x ∈ wing a) (hn : x ∉ fullOpen a.1) :
    x = center a := by
  obtain ⟨t,ht,rfl⟩ := hx
  exact congrArg _ ((wing_bounds _ ht).2.2 (fun h => hn ⟨t,h,rfl⟩))

theorem center_refined (a : WingIndex d b) : center a ∈ refined d b := by
  have closed := wing_sub_full a (center_mem a)
  refine ⟨full_rim _ closed,?_⟩
  intro h
  obtain ⟨v,hv⟩ := mem_iUnion.mp h
  by_cases eq : v=a.1
  · rw [eq] at hv
    obtain ⟨t,ht,he⟩ := hv
    have e := (a.1.1.1.route.point_isometry _).injective he
    have hh := (limits_spec a.1.1.1).2.le ht
    rw [e] at hh
    obtain ⟨z,j⟩ := a
    cases j
    · exact (lt_irrefl _) hh.1
    · exact (lt_irrefl _) hh.2
  · exact disjoint_left.mp (full_sep _ _ eq) hv closed

theorem wing_residual (a : WingIndex d b) : wing a ⊆ residual d b := by
  rintro _ ⟨t,ht,rfl⟩
  let z := a.1
  have full := wing_sub_full a ⟨t,ht,rfl⟩
  refine ⟨full_rim _ full,?_⟩
  intro h
  obtain ⟨w,hw⟩ := mem_iUnion.mp h
  obtain ⟨s,hs,he⟩ := (open_mid (z := w)).ge hw
  have hs' := w.1.1.trim.2 ⟨hs.1.le,hs.2.le⟩
  by_cases eq : w=z
  · subst w
    have se := (z.1.1.route.point_isometry _).injective he
    exact (wing_bounds _ ht).2.1 (se ▸ hs)
  · exact disjoint_left.mp (full_sep w z eq) ⟨s,hs',he⟩ full

theorem wings_cover (h : (⋃ z : Port d b, fullClosed z)=rim d b) :
    (⋃ a : WingIndex d b, wing a) = residual d b := by
  refine subset_antisymm (iUnion_subset wing_residual) ?_
  intro x hx
  obtain ⟨z,t,ht,et⟩ := mem_iUnion.mp (h.ge hx.1)
  have no : t ∉ Ioo z.1.1.lo z.1.1.hi := fun hm =>
    hx.2 (mem_iUnion.mpr ⟨z,(open_mid (z := z)).le ⟨t,hm,et⟩⟩)
  rcases le_or_gt t z.1.1.lo with hl|hl
  · exact mem_iUnion.mpr ⟨(z,false),t,⟨ht.1,hl⟩,et⟩
  · exact mem_iUnion.mpr ⟨(z,true),t,⟨le_of_not_gt (fun hh => no ⟨hl,hh⟩),ht.2⟩,et⟩

theorem overlap_center (a c : WingIndex d b) (h : (wing a ∩ wing c).Nonempty) : center a=center c := by
  obtain ⟨x,hx,hy⟩ := h
  by_cases eq : a.1=c.1
  · obtain ⟨z,e⟩ := a
    obtain ⟨w,f⟩ := c
    change z=w at eq
    subst w
    obtain ⟨t,ht,et⟩ := hx
    obtain ⟨s,hs,es⟩ := hy
    have he : t=s := (z.1.1.route.point_isometry _).injective (et.trans es.symm)
    subst s
    have lt := z.1.1.trim.1
    cases e <;> cases f
    · rfl
    · exact (not_le.mpr lt (hs.1.trans ht.2)).elim
    · exact (not_le.mpr lt (ht.1.trans hs.2)).elim
    · rfl
  · have ne₁ : x ∉ fullOpen a.1 := fun ho => disjoint_left.mp (full_sep _ _ eq) ho (wing_sub_full c hy)
    have ne₂ : x ∉ fullOpen c.1 := fun ho => disjoint_left.mp (full_sep _ _ (Ne.symm eq)) ho (wing_sub_full a hx)
    exact (vertex_if_not_open a hx ne₁).symm.trans (vertex_if_not_open c hy ne₂)

theorem all_gaps (h : Nonempty (Port d b)) :
    (⋃ g : Gap0 d b, (arc g).carrier) = residual d b := by
  obtain ⟨arcs,_,_,apart⟩ := CapPort.family d b
  refine subset_antisymm (iUnion_subset arc_sub) ?_
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (((division d b h).live_union arcs apart).ge hx)
  exact mem_iUnion.mpr ⟨⟨⟨h⟩,j⟩,hj⟩

theorem gap0_apart (u v : Gap0 d b) (hn : u ≠ v) : Disjoint (arc u).carrier (arc v).carrier := by
  obtain ⟨⟨h⟩,i⟩ := u
  obtain ⟨⟨h'⟩,j⟩ := v
  exact (division d b h).slots_disjoint i j (fun e => hn (by cases e; rfl))

private theorem connected_color {A I K : Type*} [TopologicalSpace A] [Finite I] (f : I → Set A)
    (hc : ∀ i, IsClosed (f i)) (hp : ∀ i, IsPreconnected (f i)) (color : I → K)
    (same : ∀ i j, (f i ∩ f j).Nonempty → color i=color j)
    {G : Set A} (cg : IsPreconnected G) (cover : G ⊆ ⋃ i, f i)
    {i j : I} {x y : A} (xi : x∈f i) (xg : x∈G) (yj : y∈f j) (yg : y∈G) :
    color i=color j := by
  have path := ClosedIncidence.slot_reach f hc hp cg cover xi xg yj yg
  have invariant {u v : I} (walk : ClosedIncidence.reach f u v) : color u=color v := by
    induction walk with
    | refl => rfl
    | tail _ step ih => exact ih.trans (same _ _ step)
  exact invariant path

theorem wing_in_gap {a : WingIndex d b} {g : Gap0 d b} {x : Plane}
    (hx : x ∈ wing a) (hg : x ∈ (arc g).carrier) : wing a ⊆ (arc g).carrier := by
  let f (j : Gap0 d b) := (arc j).carrier
  have cov := (all_gaps g.1.down)
  intro y hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp (cov.ge (wing_residual a hy))
  have eq := connected_color f (fun i => (Alpha.arc_upstream (arc i)).isArc.isClosed)
    (fun i => (Alpha.arc_upstream (arc i)).isArc.isConnected.isPreconnected) id
    (fun i k inter => by by_contra hn; exact inter.ne_empty (Set.disjoint_iff_inter_eq_empty.mp (gap0_apart i k hn)))
    (wing_connected a) ((wing_residual a).trans cov.ge) hg hx hj hy
  have same : g=j := eq
  simpa only [same] using hj

/-- The distinguished point of a gap is spatial: it is a true untrimmed
end, not an auxiliary midpoint. Uniqueness is as an actual point on the cap. -/
theorem unique_refined (h : (⋃ z : Port d b, fullClosed z)=rim d b) (g : Gap0 d b) :
    ∃! x : Plane, x∈(arc g).carrier ∧ x∈refined d b := by
  have cov := wings_cover h
  have xg := Alpha.arc_start_mem (arc g)
  obtain ⟨a,ha⟩ := mem_iUnion.mp (cov.ge (arc_sub g xg))
  have wg : wing a ⊆ (arc g).carrier := wing_in_gap ha xg
  refine ⟨center a,⟨wg (center_mem a),center_refined a⟩,?_⟩
  rintro y ⟨yg,yr⟩
  obtain ⟨c,hc⟩ := mem_iUnion.mp (cov.ge (arc_sub g yg))
  have col := connected_color wing wing_closed wing_connected center overlap_center
    (Alpha.arc_upstream (arc g)).isArc.isConnected.isPreconnected ((arc_sub g).trans cov.ge)
    hc yg ha xg
  exact (vertex_if_not_open c hc (fun ho => yr.2 (mem_iUnion.mpr ⟨c.1,ho⟩))).trans col

theorem marked_classification {m : Bool → Finset Plane} (hm : Retains d m) (side : Sides d m b)
    (extreme : ∀ z ∈ m b, z ∈ (Dynamics.host X Y b).extremePoints ℝ)
    (p : Pieces d) (g : Gaps p b) :
    ∃! x : Plane, x∈(arc g.val).carrier ∧ contains p (b,x) ∧
      (x ∈ Physical.rimSites (d.cuts b) ∨ x ∈ m b ∨ x ∈ cutPoints d b) := by
  obtain ⟨x,⟨hx,hv⟩,uniq⟩ := unique_refined (full_cover hm side) g.val
  refine ⟨x,⟨hx,gap_contains p g hx,(refined_iff hm side extreme (arc_sub g.val hx).1).mp hv⟩,?_⟩
  rintro y ⟨hy,_,h⟩
  exact uniq y ⟨hy,(refined_iff hm side extreme (arc_sub g.val hy).1).mpr h⟩

#print axioms wing_in_gap
#print axioms unique_refined
#print axioms marked_classification
end RegularJordan.ActualSlots.Cap

/-! # Actual successors, previous wings and the refined-vertex bijection

The refined exterior vertices are spatial points. Each one belongs to
exactly one residual complementary arc, and the two sides of a physical
cap record lead to the two different gaps of its two untrimmed vertices.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function MiddleSlots
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

theorem refined_remaining {x : Plane} (h : x ∈ refined d b) : x ∈ residual d b := by
  refine ⟨h.1,?_⟩
  intro he
  obtain ⟨z,hz⟩ := mem_iUnion.mp he
  obtain ⟨t,ht,et⟩ := (open_mid (z := z)).ge hz
  exact h.2 (mem_iUnion.mpr ⟨z,t,z.1.1.trim.2 ⟨ht.1.le,ht.2.le⟩,et⟩)

abbrev Vertices (p : Pieces d) (b : Bool) := {x : Plane // x∈refined d b ∧ contains p (b,x)}

theorem covered_has_ports (full : (⋃ z : Port d b, fullClosed z)=rim d b) : Nonempty (Port d b) := by
  obtain ⟨x,hx⟩ := (Alpha.jordanCurve_iff_upstream.mp (rim_jordan d b)).isConnected.nonempty
  obtain ⟨z,_⟩ := mem_iUnion.mp (full.ge hx)
  exact ⟨z⟩

def vertexOf (full : (⋃ z : Port d b, fullClosed z)=rim d b) (g : Gap0 d b) :=
  (unique_refined full g).choose
theorem vertex_spec (full : (⋃ z : Port d b, fullClosed z)=rim d b) (g : Gap0 d b) :
    vertexOf full g ∈ (arc g).carrier ∧ vertexOf full g ∈ refined d b :=
  (unique_refined full g).choose_spec.1

def readVertex (p : Pieces d) (full : (⋃ z : Port d b, fullClosed z)=rim d b) (g : Gaps p b) :
    Vertices p b :=
  ⟨vertexOf full g.1,(vertex_spec full g.1).2,gap_contains p g (vertex_spec full g.1).1⟩

theorem readVertex_bijective (p : Pieces d) (full : (⋃ z : Port d b, fullClosed z)=rim d b) :
    Bijective (readVertex p full) := by
  constructor
  · intro g h he
    apply Subtype.ext
    have same : vertexOf full g.1=vertexOf full h.1 := congrArg Subtype.val he
    by_contra hn
    exact disjoint_left.mp (gap0_apart g.1 h.1 hn) (vertex_spec full g.1).1
      (same ▸ (vertex_spec full h.1).1)
  · intro x
    obtain ⟨g,hg⟩ := mem_iUnion.mp ((all_gaps (covered_has_ports full)).ge (refined_remaining x.2.1))
    let a : Gaps p b := ⟨g,x.1,hg,x.2.2⟩
    have eq := (unique_refined full g).unique (vertex_spec full g) ⟨hg,x.2.1⟩
    exact ⟨a,Subtype.ext eq⟩

def gapVertices (p : Pieces d) (full : (⋃ z : Port d b, fullClosed z)=rim d b) :
    Gaps p b ≃ Vertices p b := Equiv.ofBijective _ (readVertex_bijective p full)

/-- The original-coordinate form of the exterior bijection in EULER. -/
def actualVertexEnds (p : Pieces d) (full : (⋃ z : Port d b, fullClosed z)=rim d b) :
    Rect.Rim p b ≃ Vertices p b × Bool :=
  (gapEnds p b).trans ((gapVertices p full).prodCongr (Equiv.refl Bool))

def trimTip (a : WingIndex d b) := CapPort.point a.1.1 (Flags.time a.1.1.1 a.2)
theorem trimTip_marked (a : WingIndex d b) : trimTip a ∈ marked d b := by
  obtain ⟨z,e⟩ := a
  cases e
  · exact marks_spec.mpr ⟨z,Or.inl rfl⟩
  · exact marks_spec.mpr ⟨z,Or.inr rfl⟩

def adjacent (a : WingIndex d b) : Gap0 d b := (at_mark (trimTip_marked a)).choose
theorem trimTip_adjacent (a : WingIndex d b) : trimTip a ∈ (arc (adjacent a)).carrier :=
  (at_mark (trimTip_marked a)).choose_spec.1

theorem trimTip_wing (a : WingIndex d b) : trimTip a ∈ wing a := by
  obtain ⟨z,e⟩ := a
  obtain ⟨hl,_,hr⟩ := strict_trim z.1.1
  cases e
  · exact ⟨_,right_mem_Icc.mpr hl.le,rfl⟩
  · exact ⟨_,left_mem_Icc.mpr hr.le,rfl⟩

theorem adjacent_ends (full : (⋃ z : Port d b, fullClosed z)=rim d b) (a : WingIndex d b) :
    (trimTip a=(arc (adjacent a)).start ∨ trimTip a=(arc (adjacent a)).finish) ∧
      wing a ⊆ (arc (adjacent a)).carrier ∧ vertexOf full (adjacent a)=center a := by
  have w := wing_in_gap (trimTip_wing a) (trimTip_adjacent a)
  exact ⟨(exact_arc_end _ (trimTip_adjacent a)).mp (trimTip_marked a),w,
    (unique_refined full _).unique (vertex_spec full _) ⟨w (center_mem a),center_refined a⟩⟩

theorem distinct_adjacent (full : (⋃ z : Port d b, fullClosed z)=rim d b) (z : Port d b) :
    adjacent (z,false) ≠ adjacent (z,true) := by
  intro same
  exact proper z (((adjacent_ends full (z,false)).2.2.symm.trans
    ((congrArg (vertexOf full) same).trans (adjacent_ends full (z,true)).2.2)))

/-- Every refined exterior vertex has precisely two distinct incident full
return arcs. The true arc data give this, not a prescribed valence. -/
theorem true_degree_two (full : (⋃ z : Port d b, fullClosed z)=rim d b) {x : Plane}
    (hx : x ∈ refined d b) :
    ∃ z w : Port d b, z≠w ∧ ∀ u : Port d b, x ∈ fullClosed u ↔ u=z ∨ u=w := by
  choose A hA hL hR using fun z : Port d b => Delta.arc_from_upstream (full_arc z)
  have ho (z : Port d b) : Beta.arcOpen (A z)=fullOpen z := by
    rw [Beta.arcOpen,hA,hL,hR,full_trim]
  have cover (y : Plane) (hy : y∈rim d b) : ∃ i, y∈(A i).carrier := by
    obtain ⟨v,hv⟩ := mem_iUnion.mp (full.ge hy)
    exact ⟨v,(hA v).ge hv⟩
  obtain ⟨v,hv⟩ := mem_iUnion.mp (full.ge hx.1)
  have hvv : x=head v ∨ x=foot v := by
    by_contra hn
    exact hx.2 (mem_iUnion.mpr ⟨v,(full_trim v).ge ⟨hv,hn⟩⟩)
  have eh : head v∈refined d b := center_refined (v,false)
  have ef : foot v∈refined d b := center_refined (v,true)
  have get {y : Plane} (yh:y ∈ refined d b) (ne:x≠y) :
      ∃ i j : Port d b, i ≠ j ∧ ∀ c, x∈(A c).carrier ↔ c=i ∨ c=j := by
    apply CurvedJ3.RealStar.two_at_jordan (M := refined d b) (q := y) (rim_jordan d b) A (fun i => (hA i).le.trans (full_rim i)) cover
    · intro i j neq; rw [ho,hA]; exact full_sep i j neq
    · intro i; rw [ho]; exact disjoint_left.mpr fun _ h₁ h₂ => h₂.2 (mem_iUnion.mpr ⟨i,h₁⟩)
    · exact hx.1
    · exact yh.1
    · exact ne
    · exact hx
    · exact yh
  have both : ∃ i j : Port d b, i ≠ j ∧ ∀ c, x∈(A c).carrier ↔ c=i ∨ c=j :=
    hvv.elim (fun e => get ef (fun eq => proper v (e.symm.trans eq)))
      (fun e => get eh (fun eq => proper v (eq.symm.trans e)))
  obtain ⟨i,j,hn,h⟩ := both
  exact ⟨i,j,hn,fun u => by rw [← hA]; exact h u⟩

#print axioms actualVertexEnds
#print axioms adjacent_ends
#print axioms true_degree_two
end RegularJordan.ActualSlots.Cap

/-! # The division of each true regular side, in its real affine order

Choose the consecutive refined parameters on the given original side.
They bound exactly one full actual return record, in either traversal
orientation. In particular the two neighboring records at a flat point
are the actual left and right subsegments.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

theorem refined_range (full : (⋃ z : Port d b, fullClosed z)=rim d b) :
    refined d b = range (center (d := d) (b := b)) := by
  apply subset_antisymm _ (by rintro _ ⟨a,rfl⟩; exact center_refined a)
  rintro x hx
  obtain ⟨v,hv⟩ := mem_iUnion.mp (full.ge hx.1)
  have e : x=head v ∨ x=foot v := by
    by_contra h
    exact hx.2 (mem_iUnion.mpr ⟨v,(full_trim v).ge ⟨hv,h⟩⟩)
  exact e.elim (fun h => ⟨(v,false),h.symm⟩) (fun h => ⟨(v,true),h.symm⟩)

theorem refined_finite (h : (⋃ z : Port d b, fullClosed z)=rim d b) : (refined d b).Finite := by
  rw [refined_range h]
  exact finite_range _

theorem single_record {G : Set Plane} (conn : IsConnected G) (sub : G ⊆ rim d b)
    (free : Disjoint G (refined d b)) : ∃ z : Port d b, G ⊆ fullOpen z := by
  have port {x : Plane} (hx : x∈G) : ∃ z : Port d b, x∈fullOpen z := by
    by_contra! hh
    exact disjoint_left.mp free hx ⟨sub hx,fun h => (mem_iUnion.mp h).elim hh⟩
  obtain ⟨x,hx⟩ := conn.nonempty
  obtain ⟨z,zx⟩ := port hx
  let C := fullClosed z
  let O := ⋃ i : {w : Port d b // w ≠ z}, fullClosed i.1
  have hC : IsClosed C := closed_full z
  have hO : IsClosed O := isClosed_iUnion_of_finite fun i => closed_full i.1
  have cover : G ⊆ C ∪ O := by
    intro y hy
    obtain ⟨u,hu⟩ := port hy
    have hh := ((full_trim u).le hu).1
    by_cases h : u=z
    · exact Or.inl (show y ∈ fullClosed z from h ▸ hh)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨u,h⟩,hh⟩)
  refine ⟨z,?_⟩
  intro y hy
  obtain ⟨u,hu⟩ := port hy
  by_cases h : u=z
  · exact h ▸ hu
  have ey : y∈O := mem_iUnion.mpr ⟨⟨u,h⟩,((full_trim _).le hu).1⟩
  obtain ⟨v,hv,vC,vO⟩ := isPreconnected_closed_iff.mp conn.isPreconnected C O hC hO cover
    ⟨x,hx,((full_trim _).le zx).1⟩ ⟨y,hy,ey⟩
  obtain ⟨w,hw⟩ := port hv
  have wz : w=z := by
    by_contra hn
    exact disjoint_left.mp (full_sep w z hn) hw vC
  obtain ⟨q,hq⟩ := mem_iUnion.mp vO
  exact (disjoint_left.mp (full_sep z q.1 q.2.symm) (wz ▸ hw) hq).elim

theorem side_cell {p q : Plane} (ne : p≠q) (side : segment ℝ p q ⊆ rim d b)
    {a c : ℝ} (ha : 0≤a) (hc : c≤1) (ac : a<c)
    (va : AffineMap.lineMap p q a ∈ refined d b) (vc : AffineMap.lineMap p q c ∈ refined d b)
    (clean : ∀ t∈Ioo a c, AffineMap.lineMap p q t ∉ refined d b) :
    ∃! z : Port d b, fullClosed z = segment ℝ (AffineMap.lineMap p q a) (AffineMap.lineMap p q c) ∧
      ∀ t∈Ioo a c, AffineMap.lineMap p q t ∈ fullOpen z := by
  let f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p q
  have cf : Continuous f := AffineMap.lineMap_continuous
  let G := f '' Ioo a c
  have hG : IsConnected G := (isConnected_Ioo ac).image f cf.continuousOn
  have sub : G⊆rim d b := by
    rintro _ ⟨t,ht,rfl⟩
    apply side
    rw [segment_eq_image_lineMap]
    exact ⟨t,⟨ha.trans ht.1.le,ht.2.le.trans hc⟩,rfl⟩
  have di : Disjoint G (refined d b) := by
    apply disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact clean t ht
  obtain ⟨z,hz⟩ := single_record hG sub di
  have allp : Icc a c ⊆ f ⁻¹' fullClosed z := by
    rw [← closure_Ioo ac.ne]
    exact closure_minimal (fun t ht => ((full_trim z).le (hz ⟨t,ht,rfl⟩)).1) ((closed_full z).preimage cf)
  have endpoint {t : ℝ} (ht : t∈Icc a c) (bad : f t ∈ refined d b) :
      f t = head z ∨ f t=foot z := by
    by_contra no
    exact bad.2 (mem_iUnion.mpr ⟨z,(full_trim z).ge ⟨allp ht,no⟩⟩)
  have l := endpoint (left_mem_Icc.mpr ac.le) va
  have r := endpoint (right_mem_Icc.mpr ac.le) vc
  have dif : f a ≠ f c := (AffineMap.lineMap_injective ℝ ne).ne ac.ne
  have hseg : fullClosed z = segment ℝ (head z) (foot z) := CapPort.point_segment _ (limits_spec _).1.le
  refine ⟨z,⟨?_,fun t ht => hz ⟨t,ht,rfl⟩⟩,?_⟩
  · change fullClosed z = segment ℝ (f a) (f c)
    rcases l with l|l <;> rcases r with r|r
    · exact (dif (l.trans r.symm)).elim
    · rwa [l,r]
    · rw [l,r,segment_symm]; exact hseg
    · exact (dif (l.trans r.symm)).elim
  · rintro w ⟨_,hw⟩
    by_contra hn
    let t := (a+c)/2
    have ht : t∈Ioo a c := ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
    exact disjoint_left.mp (full_sep w z hn) (hw t ht) (((full_trim z).le (hz ⟨t,ht,rfl⟩)).1)

theorem side_record_at (full : (⋃ z : Port d b, fullClosed z)=rim d b)
    {p q : Plane} (ne : p≠q) (side : segment ℝ p q ⊆ rim d b)
    (hp : p∈refined d b) (hq : q∈refined d b) (t : ℝ) (ht : t∈Icc 0 1) :
    ∃ a c : ℝ, 0≤a ∧ c≤1 ∧ a<c ∧ t∈Icc a c ∧
      AffineMap.lineMap p q a ∈ refined d b ∧ AffineMap.lineMap p q c ∈ refined d b ∧
      (∀ s∈Ioo a c, AffineMap.lineMap p q s ∉ refined d b) ∧
      ∃! z : Port d b, fullClosed z = segment ℝ (AffineMap.lineMap p q a) (AffineMap.lineMap p q c) ∧
        ∀ s∈Ioo a c, AffineMap.lineMap p q s∈fullOpen z := by
  let f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p q
  have fin : (f ⁻¹' refined d b).Finite := (refined_finite full).preimage (AffineMap.lineMap_injective ℝ ne).injOn
  let Z := fin.toFinset
  have memZ (s : ℝ) : s∈Z ↔ f s ∈ refined d b := fin.mem_toFinset
  have zero : 0∈Z := (memZ _).mpr (by simpa [f] using hp)
  have one : 1∈Z := (memZ _).mpr (by simpa [f] using hq)
  obtain ⟨a,ha,c,hc,a0,c1,ac,it,miss⟩ := Dynamics.cell_at Z zero one ht
  have clean (s : ℝ) (hs : s∈Ioo a c) : f s∉refined d b :=
    fun h => disjoint_left.mp miss hs ((memZ s).mpr h)
  exact ⟨a,c,a0,c1,ac,it,(memZ _).mp ha,(memZ _).mp hc,clean,
    side_cell ne side a0 c1 ac ((memZ _).mp ha) ((memZ _).mp hc) clean⟩

/-- The explicit regular-polygon corner marks satisfy extremality in
the actual Euclidean hosts; the two independent poses may include any
choices of center and nonzero frame. -/
def regularMarks (c u e v : ℂ) (n m : ℕ) : Bool → Finset Plane
  | false => Finset.univ.image (RegularJordan.vertex c u n)
  | true => Finset.univ.image (RegularJordan.vertex e v m)

theorem regular_extreme (c u e v : ℂ) (n m : ℕ) (b : Bool) :
    ∀ x ∈ regularMarks c u e v n m b,
      x ∈ (Dynamics.host (RegularJordan.host c u n) (RegularJordan.host e v m) b).extremePoints ℝ := by
  cases b
  · intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact RegularJordan.vertex_extreme _ _ _ i
  · intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact RegularJordan.vertex_extreme _ _ _ i

#print axioms single_record
#print axioms side_record_at
#print axioms regular_extreme
end RegularJordan.ActualSlots.Cap

/-! # Refined gap counts and the physical local charge

A trim mark on a true corner is classified as a corner even if multiple
pieces meet there. The remaining old roots are strictly non-corner.
Added exterior cuts are a disjoint third category; their identification
with the charged singular-path starts is at the exact same tagged point.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

theorem actual_cut (u : Dynamics.State d) :
    encode d u ∈ rQ d ↔ u∈Return.exceptional (Dynamics.F d) (Dynamics.exterior d) (Dynamics.singular d) :=
  Conjugacy.exceptional_iff (encode d) (encode_injective d) (realF_encode d)

theorem cut_location {x : Plane} (h : x∈cutPoints d b) :
    x∈refined d b ∧ x ∉ Physical.sites (d.cuts b) ∧
      x∉(Dynamics.host X Y b).extremePoints ℝ := by
  obtain ⟨u,hb,hp,hq⟩ := h
  have he := ((actual_cut u).mp hq).1
  have hr : x ∈ rim d b := by
    change u.1.2.2 ∈ frontier (Dynamics.host X Y u.1.1) at he
    rwa [hb,hp] at he
  have no : x ∉ Physical.sites (d.cuts b) := by
    intro hx
    apply disjoint_left.mp (terminal_disjoint d) he
    change u.1.2.2 ∈ Physical.sites (d.cuts u.1.1)
    rw [hp,hb]; exact hx
  have nc : x ∉ (Dynamics.host X Y b).extremePoints ℝ := by
    obtain ⟨A,hA,_,atx⟩ := u.2
    have sub : A ⊆ Dynamics.host X Y u.1.1 := hA.2.1.trans
      (frontier_subset_closure.trans (((partition D _).closed _).closure_eq.le.trans ((partition D _).subset_host _)))
    exact hp ▸ hb ▸ Straight.through_not_extreme sub atx
  refine ⟨⟨hr,?_⟩,no,nc⟩
  intro h
  obtain ⟨z,t,ht,et⟩ := mem_iUnion.mp h
  obtain ⟨v,ev,bv,xv,_,_⟩ := CapPort.state z.1 ht
  have eq := CapPort.exterior_injective he (hb.trans (bv.trans z.2).symm) (hp.trans (xv.trans et).symm)
  have eg : CapPort.code z.1 t ∈ good d := by
    obtain ⟨r,_,er⟩ := (CapPort.recAt z.1).2
    exact connectedComponentIn_subset _ _ (er.ge ((CapPort.code_image z.1).le ⟨t,ht,rfl⟩))
  exact eg.2 ((congrArg (encode d) eq).trans ev ▸ hq)

abbrev LocalCut (p : Pieces d) (b : Bool) := {x : Plane // x ∈ cutPoints d b ∧ contains p (b,x)}
abbrev BothCuts (p : Pieces d) :=
  {z : Bool × Plane // z.2 ∈ cutPoints d z.1 ∧ contains p z}

def realCut (p : Pieces d) (z : Cuts p) : BothCuts p := by
  let u := z.1.val
  exact ⟨(u.1.1,u.1.2.2),⟨u,rfl,rfl,(actual_cut u).mpr z.1.2⟩,z.2⟩

theorem realCut_bijective (p : Pieces d) : Bijective (realCut p) := by
  constructor
  · intro z w he
    have e := congrArg Subtype.val he
    have hb : z.1.val.1.1 = w.1.val.1.1 := congrArg (fun q : Bool × Plane => q.1) e
    have hx : z.1.val.1.2.2 = w.1.val.1.2.2 := congrArg (fun q : Bool × Plane => q.2) e
    exact Subtype.ext (Subtype.ext (CapPort.exterior_injective z.1.2.1 hb hx))
  · rintro ⟨⟨k,x⟩,⟨u,hb,hx,hq⟩,hp⟩
    have hpt : (u.1.1,u.1.2.2) = (k,x) := Prod.ext hb hx
    exact ⟨⟨⟨u,(actual_cut u).mp hq⟩,hpt ▸ hp⟩,Subtype.ext hpt⟩

def localCut_levels (p : Pieces d) : BothCuts p ≃ LocalCut p false ⊕ LocalCut p true where
  toFun z := by
    obtain ⟨⟨k,x⟩,hx⟩ := z
    cases k
    · exact .inl ⟨x,hx⟩
    · exact .inr ⟨x,hx⟩
  invFun
    | .inl z => ⟨(false,z.1),z.2⟩
    | .inr z => ⟨(true,z.1),z.2⟩
  left_inv := by rintro ⟨⟨k,x⟩,hx⟩; cases k <;> rfl
  right_inv := by rintro (⟨x,hx⟩|⟨x,hx⟩) <;> rfl

instance finiteLocalCut (p : Pieces d) (b : Bool) : Finite (LocalCut p b) := by
  letI := (cuts_finite d b).fintype
  exact Finite.of_injective (fun x : LocalCut p b => (⟨x.1,x.2.1⟩ : cutPoints d b))
    (fun _ _ h => Subtype.ext (congrArg (fun a : ↥(cutPoints d b) => a.1) h))

theorem local_added_bound (p : Pieces d) :
    Nat.card (LocalCut p false) + Nat.card (LocalCut p true) ≤ Nat.card (Triple p false) + Nat.card (Triple p true) := by
  have e := (Equiv.ofBijective _ (realCut_bijective p)).trans (localCut_levels p)
  have bound := local_charge_bound p
  rw [Nat.card_congr e] at bound
  letI := Fintype.ofFinite (LocalCut p false)
  letI := Fintype.ofFinite (LocalCut p true)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_sum] using bound

abbrev TrueTip (m : Bool → Finset Plane) (p : Pieces d) (b : Bool) :=
  {x : Vertices p b // x.val ∈ m b}
abbrev OpenRoot (m : Bool → Finset Plane) (p : Pieces d) (b : Bool) :=
  {x : Vertices p b // x.val ∉ m b ∧ x.val ∈ Physical.rimSites (d.cuts b)}

def classify {m : Bool → Finset Plane} (hm : Retains d m) (sides : Sides d m b)
    (extreme : ∀ x ∈ m b, x ∈ (Dynamics.host X Y b).extremePoints ℝ) (p : Pieces d)
    (x : Vertices p b) : TrueTip m p b ⊕ (OpenRoot m p b ⊕ LocalCut p b) := by
  by_cases h : x.val ∈ m b
  · exact .inl ⟨x,h⟩
  by_cases r : x.val ∈ Physical.rimSites (d.cuts b)
  · exact .inr (.inl ⟨x,h,r⟩)
  exact .inr (.inr ⟨x.val,((refined_iff hm sides extreme x.2.1.1).mp x.2.1).elim
    (fun q => (r q).elim) (fun q => q.resolve_left h),x.2.2⟩)

def forgetLabel {m : Bool → Finset Plane} (p : Pieces d) (b : Bool) :
    TrueTip m p b ⊕ (OpenRoot m p b ⊕ LocalCut p b) → Vertices p b
  | .inl z => z.1
  | .inr (.inl z) => z.1
  | .inr (.inr z) => ⟨z.1,(cut_location z.2.1).1,z.2.2⟩

def tipRootCut {m : Bool → Finset Plane} (hm : Retains d m) (sides : Sides d m b)
    (extreme : ∀ x ∈ m b, x ∈ (Dynamics.host X Y b).extremePoints ℝ) (p : Pieces d) :
    Vertices p b ≃ (TrueTip m p b ⊕ (OpenRoot m p b ⊕ LocalCut p b)) where
  toFun := classify hm sides extreme p
  invFun := forgetLabel p b
  left_inv x := by
    unfold classify
    split
    · rfl
    · split <;> rfl
  right_inv := by
    rintro (⟨x,h⟩|⟨x,hn,hr⟩|⟨x,hq,hp⟩)
    · simp [classify,forgetLabel,h]
    · simp [classify,forgetLabel,hn,hr]
    · have notM : x∉m b := fun h => (cut_location hq).2.2 (extreme x h)
      have notR : x∉Physical.rimSites (d.cuts b) := fun h => (cut_location hq).2.1 (Finset.mem_union_left _ h)
      simp [classify,forgetLabel,notM,notR]

#print axioms realCut_bijective
#print axioms local_added_bound
#print axioms tipRootCut
end RegularJordan.ActualSlots.Cap
