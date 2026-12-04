import CurvedDudeney.Alpha.Marks

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set unitInterval

/-- A compact initial subarc, with a whole relative neighborhood of
its starting point and not containing the other endpoint. -/
theorem initial_boundary_arc {A : Set Plane} {x y : Plane}
    (hA : Schoenflies.IsArcBetween A x y) :
    ∃ a : Arc, a.start = x ∧ a.carrier ⊆ A ∧ y ∉ a.carrier ∧
      ∃ ρ : ℝ, 0 < ρ ∧ A ∩ Metric.ball x ρ ⊆ a.carrier := by
  obtain ⟨f,hc,hi,hr,hx,hy⟩ := hA
  have hhalf : (1/2 : ℝ) ∈ I := by constructor <;> norm_num
  have hprefix : Schoenflies.IsArcBetween (f '' Icc 0 (1/2)) (f 0) (f (1/2)) := by
    rw [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)]
    exact Schoenflies.isArcBetween_subarc_of_injOn_I hc hi Schoenflies.zero_mem_I hhalf
      (by norm_num)
  obtain ⟨a,ha,hs,_⟩ := arc_of_upstream hprefix
  have hsub : Icc (0 : ℝ) (1/2) ⊆ I := Icc_subset_Icc le_rfl hhalf.2
  refine ⟨a,hs.trans hx,?_,?_,?_⟩
  · rw [ha,← hr]
    exact image_mono hsub
  · rw [ha,← hy]
    rintro ⟨t,ht,he⟩
    have ht' := hi (hsub ht) Schoenflies.one_mem_I he
    linarith [ht.2]
  have hx' : x ∈ f '' (Ioo (-1) (1/2) ∩ I) :=
    ⟨0,⟨by constructor <;> norm_num,Schoenflies.zero_mem_I⟩,hx⟩
  obtain ⟨ρ,hρ,hball⟩ :=
    Schoenflies.exists_ball_inter_subset_image hc hi isOpen_Ioo hx'
  refine ⟨ρ,hρ,?_⟩
  intro z hz
  have hz' : z ∈ Metric.ball x ρ ∩ f '' I := ⟨hz.2,hr.ge hz.1⟩
  obtain ⟨t,ht,he⟩ := hball hz'
  exact ha.ge ⟨t,⟨ht.2.1,ht.1.2.le⟩,he⟩

/-- Each actual owner has two compact germs which exhaust its local
boundary. This assertion does not yet choose the positive traversal. -/
theorem boundaryGerms_exists {D : Three} {c : Placement} {x : Plane} {i : Fin 3}
    (hi : i ∈ actualOwners D c x) : Nonempty (BoundaryGerms D c x i) := by
  let C := frontier (D.placed c i)
  have hx : x ∈ C := (mem_actualOwners D c x i).mp hi
  have hj := (jordanPieceTopology _ (placedJordan D c i)).2.2.2.2
  have hinf : C.Infinite := curve_infinite hj
  have hy' : ∃ y ∈ C, y ≠ x := by
    by_contra! h
    exact hinf ((Set.finite_singleton x).subset fun y hy => h y hy)
  obtain ⟨y,hy,hne⟩ := hy'
  obtain ⟨A,B,hA,hB,hcov,hmeet⟩ :=
    (jordanCurve_iff_upstream.mp hj).two_arcs hx hy hne.symm
  obtain ⟨a,ha,haA,hay,ρ,hρ,hlocalA⟩ := initial_boundary_arc hA
  obtain ⟨b,hb,hbB,hby,tau,htau,hlocalB⟩ := initial_boundary_arc hB
  have haC : a.carrier ⊆ C := haA.trans (subset_union_left.trans hcov.le)
  have hbC : b.carrier ⊆ C := hbB.trans (subset_union_right.trans hcov.le)
  have hab : a.carrier ∩ b.carrier = {x} := by
    refine subset_antisymm ?_ ?_
    · rintro z ⟨hz,hz'⟩
      have hm := hmeet.le ⟨haA hz,hbB hz'⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with h | h
      · exact h
      · exact (hay (h ▸ hz)).elim
    · intro z hz
      have he : z = x := hz
      subst z
      exact ⟨⟨⟨0,Schoenflies.zero_mem_I⟩,ha⟩,
        ⟨⟨0,Schoenflies.zero_mem_I⟩,hb⟩⟩
  refine ⟨⟨a,b,ha,hb,haC,hbC,hab, min ρ tau,lt_min hρ htau,?_⟩⟩
  refine subset_antisymm ?_ ?_
  · rintro z ⟨hz,hzb⟩
    refine ⟨?_,hzb⟩
    rcases hcov.ge hz with hza | hzb'
    · exact Or.inl (hlocalA ⟨hza,Metric.ball_subset_ball (min_le_left _ _) hzb⟩)
    · exact Or.inr (hlocalB ⟨hzb',Metric.ball_subset_ball (min_le_right _ _) hzb⟩)
  · rintro z ⟨hz,hzb⟩
    exact ⟨hz.elim (fun h => haC h) (fun h => hbC h),hzb⟩

/-- The two first exits of the actual germs exist at every sufficiently
small positive radius and are different points of the circle. -/
theorem boundaryGerms_firstExits {D : Three} {c : Placement} {x : Plane} {i : Fin 3}
    (G : BoundaryGerms D c x i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
      ∃ (E : FirstExit G.incoming r) (F : FirstExit G.outgoing r), E.point ≠ F.point := by
  let ρ := min (dist G.incoming.finish G.incoming.start)
    (dist G.outgoing.finish G.outgoing.start)
  have ha : 0 < dist G.incoming.finish G.incoming.start :=
    dist_pos.mpr (arc_start_ne_finish G.incoming).symm
  have hb : 0 < dist G.outgoing.finish G.outgoing.start :=
    dist_pos.mpr (arc_start_ne_finish G.outgoing).symm
  refine ⟨ρ,lt_min ha hb,?_⟩
  intro r hr hrρ
  obtain ⟨E⟩ := firstExit_exists G.incoming hr (hrρ.le.trans (min_le_left _ _))
  obtain ⟨F⟩ := firstExit_exists G.outgoing hr (hrρ.le.trans (min_le_right _ _))
  refine ⟨E,F,?_⟩
  intro he
  have hm : E.point ∈ G.incoming.carrier ∩ G.outgoing.carrier :=
    ⟨⟨E.parameter,rfl⟩,⟨F.parameter,he.symm⟩⟩
  have hx : E.point = x := G.meet.le hm
  exact firstExit_ne_start E (hx.trans G.incomingStart.symm)

#print axioms boundaryGerms_exists
#print axioms boundaryGerms_firstExits

end CurvedDudeney.Alpha
