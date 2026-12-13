import CurvedDudeney.Direct.InwardNormal

/-!
Eliminate the last numerical exception for the actual return pairing.
The conclusions depend on retained sites, the component cell and angle
laws, and transport of intrinsic ends.
-/
set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier.Assignment
open Set Beta DiskCount
open scoped Classical
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {J : IncidenceGeometry I} {S : SkeletonCertificate F}
  {A : Type} [Fintype A] (L : Assignment A) {G : Finset (Band (Occ F))}

theorem no_exception (H : L.Geometry J S) (ends : L.KeepsEnds F)
    (P : (system J S).straight.Pairing G)
    (cover : Band.Cover ((system J S).straight.points (system J S).matching.regular) G)
    (counts : Counts (L.components J S H).rows P.representatives.card (J.junctions .source).card
      (J.junctions .target).card (G.filter fun g => g.label.1 = false).card
      (G.filter fun g => ¬ g.label.1 = false).card)
    (six : P.representatives.card = 6) (two : total (L.components J S H).rows sd = 2) : False := by
  have tgt : (J.junctions .target).card = 2 := by
    rcases (alternatives counts).2 with ordinary | seven | exc <;> omega
  obtain ⟨g, u, v, i, j, s, ga, gb, hu, hv, _, hs, property⟩ :=
    L.exceptional_trace H ends P cover counts six two
  have leg := P.legs g
  rw [ga, gb] at leg
  choose b f track using property
  obtain ⟨n, _, src, junction, arr⟩ := corner_arrival tgt leg hu hv hs b f
    (fun n => (track n).1) (fun n => (track n).2.2.1)
  obtain ⟨l, r, edge, hr, eq⟩ := (track n).1.normal_at_arrival src arr
  exact (track n).2.2.2 src junction l edge r hr eq

theorem disk_count (H : L.Geometry J S) :
    total (L.components J S H).rows td + total (L.components J S H).rows sd =
      (Finset.univ.filter fun i => L.rank i = 0).card := by
  rw [Components.sum_rows, Components.sum_rows, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ Finset.univ.filter (fun i => L.rank i = 0), (1 : ℕ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      change td (L.row J S i) + sd (L.row J S i) = _
      simp only [td, sd, row]
      split_ifs <;> omega
    _ = _ := by simp

/-- Turn the triangle count into a statement about the location of each vertex. -/
theorem triangle_disk (H : L.Geometry J S) {m jT jS LT LS : ℕ}
    (counts : Counts (L.components J S H).rows m jT jS LT LS)
    (one : total (L.components J S H).rows td = 1)
    (zero : total (L.components J S H).rows loss = 0) :
    (∀ i, L.rank i ≤ 1) ∧
    ∃ i, L.rank i = 0 ∧ ∀ p, OuterCorner .source p → L.locate (false, p) = i := by
  have row_bound (i : A) := normalRows counts one zero (L.row J S i)
    (List.mem_map.mpr ⟨i, by simp, rfl⟩)
  let i := L.locate (false, xy 0 0)
  have pos : 0 < (L.row J S i).t := Finset.card_pos.mpr
    (show (L.atLevel i false (corners .source)).Nonempty from
      ⟨xy 0 0, Finset.mem_filter.mpr ⟨by simp [corners], rfl⟩⟩)
  have eq := (row_bound i).2
  unfold td at eq
  split at eq
  · rename_i hi
    refine ⟨fun j => (row_bound j).1, i, hi.1, fun p hp => ?_⟩
    have all : L.atLevel i false (corners .source) = corners .source :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
        rw [corners_source]
        change 3 ≤ (L.row J S i).t
        omega)
    exact (Finset.mem_filter.mp (all.ge ((mem_corners _ _).mpr hp))).2
  · omega

/-- The number of rank-zero components is m - 4, and all three triangle
vertices belong to one of them. No component has rank greater than one. -/
theorem classification (H : L.Geometry J S) (ends : L.KeepsEnds F) :
    ∃ (G : Finset (Band (Occ F))) (P : (system J S).straight.Pairing G),
      Band.Cover ((system J S).straight.points (system J S).matching.regular) G ∧
      (P.representatives.card = 6 ∨
        P.representatives.card = 7 ∧ (splitTips J .target).card = 0) ∧
      (Finset.univ.filter fun i => L.rank i = 0).card + 4 = P.representatives.card ∧
      (∀ i, L.rank i ≤ 1) ∧
      ∃ i, L.rank i = 0 ∧ ∀ p, OuterCorner .source p → L.locate (false, p) = i := by
  obtain ⟨G, P, cover, counts⟩ := L.counts J S H
  refine ⟨G, P, cover, ?_⟩
  rw [← L.disk_count H]
  rcases (alternatives counts).2 with ⟨six, one, sq, zero⟩ | ⟨seven, one, sq, zero, split⟩ | exc
  · exact ⟨.inl six, by omega, L.triangle_disk H counts one zero⟩
  · rw [L.total_split J S H] at split
    exact ⟨.inr ⟨seven, split⟩, by omega, L.triangle_disk H counts one zero⟩
  · exact (L.no_exception H ends P cover counts exc.1 exc.2.1).elim

end CurvedDudeney.Direct.Carrier.Assignment
