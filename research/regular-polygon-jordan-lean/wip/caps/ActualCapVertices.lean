import RegularJordan.ActualCapFull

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
