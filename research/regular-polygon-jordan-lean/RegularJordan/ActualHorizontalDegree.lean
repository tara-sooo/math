import RegularJordan.ActualHorizontalGrid
/-! Pointwise degree in the original physical three-curve subdivision:
a retained endpoint of a crosscut contributes one, an interior point two,
and a retained rim point two. The estimate is exact at tangencies, including
when both crosscuts end at one and the same old rim site. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.Horizontal
open Set CurvedDudeney RegularPolygonJordan.Physical
open scoped Classical
variable {E F : Type*} {S T M : Set Plane}

theorem Mesh.tiles_between [Finite E] (G : Mesh S M E) (fm : M.Finite) {C : Set Plane}
    {x y : Plane} (a : Schoenflies.IsArcBetween C x y) (hs : C ⊆ S) (l : x∈M) (r : y∈M) :
    Tiled G C := by
  obtain ⟨c,hc,hl,hr⟩ := Alpha.arc_of_upstream a
  rw [← hc] at hs ⊢
  exact G.tiles_arc fm c hs (hl ▸ l) (hr ▸ r)

private theorem rooted {a b : Arc} (hs : b.carrier⊆a.carrier) (hp : a.start∈b.carrier) :
    ∃ r, b.carrier = a.point '' Icc Beta.parameterZero r := by
  obtain ⟨l,r,_,eq⟩ := Beta.arc_interval_of_containment a b hs
  obtain ⟨t,ht,et⟩ := eq.le hp
  have h : t=Beta.parameterZero := a.injective et
  have h0 := ht.1
  rw [h] at h0
  exact ⟨r,(le_antisymm h0 (Beta.parameterZero_le l)) ▸ eq⟩

theorem Tiled.one_end {G : Mesh S M E} {C : Set Plane} (tile : Tiled G C) {x y : Plane}
    (arc : Schoenflies.IsArcBetween C x y) :
    ∃! e, x∈(G.edge e).carrier ∧ (G.edge e).carrier⊆C := by
  obtain ⟨u,hu,su⟩ := tile x arc.left_mem
  refine ⟨u,⟨hu,su⟩,?_⟩
  rintro v ⟨hv,sv⟩
  by_contra ne
  obtain ⟨a,ha,hl,_⟩ := Alpha.arc_of_upstream arc
  obtain ⟨l,el⟩ := rooted (su.trans ha.ge) (hl ▸ hu)
  obtain ⟨r,er⟩ := rooted (sv.trans ha.ge) (hl ▸ hv)
  rcases le_total l r with le|le
  · obtain ⟨z,hz⟩ := (Alpha.arc_upstream (G.edge u)).isConnected_diff.nonempty
    exact disjoint_left.mp (G.sep _ _ (Ne.symm ne)) hz (er.ge (image_mono (Icc_subset_Icc le_rfl le) (el.le hz.1)))
  · obtain ⟨z,hz⟩ := (Alpha.arc_upstream (G.edge v)).isConnected_diff.nonempty
    exact disjoint_left.mp (G.sep _ _ ne) hz (el.ge (image_mono (Icc_subset_Icc le_rfl le) (er.le hz.1)))

def mass [Fintype E] (G : Mesh S M E) (x : Plane) : ℕ :=
  (Finset.univ.filter (fun e => x∈(G.edge e).carrier)).card

theorem mass_join [Fintype E] [Fintype F] (A : Mesh S M E) (B : Mesh T M F)
    (hits : S∩T⊆M) (x : Plane) : mass (A.join B hits) x = mass A x + mass B x := by
  simp only [mass,Finset.card_filter,Fintype.sum_sum_type,Mesh.join,Sum.elim_inl,Sum.elim_inr]
  rfl

private theorem mass_one [Fintype E] {G : Mesh S M E} {x : Plane}
    (h : ∃! i, x∈(G.edge i).carrier) : mass G x=1 := by
  obtain ⟨i,hi,uniq⟩ := h
  apply Finset.card_eq_one.mpr
  refine ⟨i,?_⟩
  ext j; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  exact ⟨uniq j,fun eq => eq ▸ hi⟩

private theorem mass_two [Fintype E] {G : Mesh S M E} {x : Plane}
    (h : ∃ i j : E, i≠j ∧ ∀ k,x∈(G.edge k).carrier ↔ k=i ∨ k=j) : mass G x=2 := by
  obtain ⟨i,j,ne,which⟩ := h
  apply Finset.card_eq_two.mpr
  refine ⟨i,j,ne,?_⟩
  ext k; simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using which k

theorem mass_absent [Fintype E] (G : Mesh S M E) {x : Plane} (out : x∉S) : mass G x=0 := by
  have n (e : E) : x∉(G.edge e).carrier := fun h => out (G.sub e h)
  simp [mass,n]

theorem arc_mass [Fintype E] (a : Arc) (G : Mesh a.carrier M E) (fm : M.Finite)
    (l : a.start∈M) (r : a.finish∈M) {x : Plane} (xm : x∈M) :
    mass G x = if x=a.start ∨ x=a.finish then 1 else if x∈a.carrier then 2 else 0 := by
  let tile : Tiled G a.carrier := fun z hz => by obtain ⟨e,he⟩ := G.cover z hz; exact ⟨e,he,G.sub e⟩
  by_cases endpoint : x=a.start ∨ x=a.finish
  · rw [if_pos endpoint]
    apply mass_one
    have one {u v : Plane} (c : Schoenflies.IsArcBetween a.carrier u v) : ∃! e, u∈(G.edge e).carrier := by
      obtain ⟨e,pe,uniq⟩ := tile.one_end c
      exact ⟨e,pe.1,fun j hj => uniq j ⟨hj,G.sub j⟩⟩
    rcases endpoint with rfl|rfl
    · exact one (Alpha.arc_upstream a)
    · exact one (Alpha.arc_upstream a).reverse
  rw [if_neg endpoint]
  by_cases onArc : x∈a.carrier
  · rw [if_pos onArc]
    obtain ⟨A,B,hA,hB,eq,meet⟩ := (Alpha.arc_upstream a).exists_split onArc
      (fun hx => endpoint (Or.inl hx)) (fun hx => endpoint (Or.inr hx))
    have ta := G.tiles_between fm hA (subset_union_left.trans eq.le) l xm
    have tb := G.tiles_between fm hB (subset_union_right.trans eq.le) xm r
    obtain ⟨i,⟨hi,ia⟩,iu⟩ := ta.one_end hA.reverse
    obtain ⟨j,⟨hj,jb⟩,ju⟩ := tb.one_end hB
    apply mass_two
    refine ⟨i,j,?_,fun k => ⟨?_,?_⟩⟩
    · rintro rfl
      obtain ⟨y,hy⟩ := (Alpha.arc_upstream (G.edge i)).isConnected_diff.nonempty
      have ex : y=x := meet.le ⟨ia hy.1,jb hy.1⟩
      exact disjoint_left.mp (G.free i) hy (ex ▸ xm)
    · intro hk
      obtain ⟨y,hy⟩ := (Alpha.arc_upstream (G.edge k)).isConnected_diff.nonempty
      exact (eq.ge (G.sub k hy.1)).imp (fun h => iu k ⟨hk,ta.on_open k hy h⟩)
        (fun h => ju k ⟨hk,tb.on_open k hy h⟩)
    · rintro (rfl|rfl); exact hi; exact hj
  · rw [if_neg onArc]; exact mass_absent G onArc

theorem rim_mass [Fintype E] (G : Mesh S M E) (curve : IsJordanCurve S)
    {a b : Plane} (ah : a∈S) (bh : b∈S) (ne : a≠b) (am : a∈M) (bm : b∈M)
    {x : Plane} (hm : x∈M) : mass G x = if x∈S then 2 else 0 := by
  by_cases inside : x∈S
  · rw [if_pos inside]
    apply mass_two
    have get (y : Plane) (hy : y∈S) (hne : x≠y) (ym : y∈M) :=
      CurvedJ3.RealStar.two_at_jordan curve G.edge G.sub G.cover G.sep G.free inside hy hne hm ym
    by_cases e : x=a
    · exact get b bh (e ▸ ne) bm
    · exact get a ah e am
  · rw [if_neg inside]; exact mass_absent G inside

#print axioms arc_mass
#print axioms rim_mass
end RegularJordan.Horizontal
