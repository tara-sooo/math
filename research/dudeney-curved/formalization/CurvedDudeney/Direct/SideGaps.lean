import CurvedDudeney.Direct.ExteriorSize

/-!
Cut each open side at the actual junctions in its interior. A junction
at a polygon corner is already an endpoint and contributes no new gap.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set
open scoped Classical
variable {D : Three} {I : Incidence D}

/-- Only open sides need unique coordinates. Their common endpoints
are handled separately. -/
structure Sides (c : Placement) (n : ℕ) where
  edge : Fin n → ℝ →ᵃ[ℝ] Plane
  width : ℝ
  pos : 0 < width
  inj : ∀ i, Function.Injective (edge i)
  disjoint : ∀ {i j t u}, t ∈ Ioo 0 width → u ∈ Ioo 0 width →
    edge i t = edge j u → i = j
  inside : ∀ i t, t ∈ Ioo 0 width →
    edge i t ∈ frontier (outerRegion c) ∧ ¬ OuterCorner c (edge i t)
  covers : ∀ z ∈ frontier (outerRegion c), ¬ OuterCorner c z →
    ∃ i t, t ∈ Ioo 0 width ∧ edge i t = z
  tips : ∀ i, OuterCorner c (edge i 0) ∧ OuterCorner c (edge i width)

def splitTips (J : IncidenceGeometry I) (c : Placement) :=
  (J.junctions c).filter (OuterCorner c)

def flatJunctions (J : IncidenceGeometry I) (c : Placement) :=
  (J.junctions c).filter fun z => ¬ OuterCorner c z

theorem junction_partition (J : IncidenceGeometry I) (c : Placement) :
    (splitTips J c).card + (flatJunctions J c).card = (J.junctions c).card :=
  Finset.card_filter_add_card_filter_not (s := J.junctions c) (OuterCorner c)

namespace Sides
variable {c : Placement} {n : ℕ} (B : Sides c n)

def regular (J : IncidenceGeometry I) (i : Fin n) (t : ℝ) :=
  t ∈ Ioo 0 B.width ∧ B.edge i t ∉ J.junctions c

private theorem cut (H : Finset Plane)
    (sub : ∀ z ∈ H, z ∈ frontier (outerRegion c) ∧ ¬ OuterCorner c z) :
    ∃ G : Finset (Band (Fin n)),
      Band.Cover (fun i t => t ∈ Ioo 0 B.width ∧ B.edge i t ∉ H) G ∧
      G.card = n + H.card := by
  induction H using Finset.induction_on with
  | empty =>
    let side : Fin n ↪ Band (Fin n) :=
      ⟨fun i => ⟨i, 0, B.width⟩, fun _ _ h => congrArg Band.label h⟩
    refine ⟨Finset.univ.map side, ⟨?_, ?_⟩, by simp⟩
    · intro g hg
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hg
      exact ⟨B.pos, fun _ l r => ⟨⟨l, r⟩, by simp⟩,
        fun h => lt_irrefl _ h.1.1, fun h => lt_irrefl _ h.1.2⟩
    · intro i t h
      exact ⟨side i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl, h.1⟩
  | @insert z H fresh ih =>
    obtain ⟨G, cov, num⟩ := ih (fun x hx => sub x (Finset.mem_insert_of_mem hx))
    obtain ⟨hz, nc⟩ := sub z (Finset.mem_insert_self _ _)
    obtain ⟨i, t, ht, rfl⟩ := B.covers z hz nc
    obtain ⟨G', cov', card⟩ := cov.cut i t ⟨ht, fresh⟩
    refine ⟨G', ?_, by rw [card, num, Finset.card_insert_of_notMem fresh, Nat.add_assoc]⟩
    have eq : (fun j u => u ∈ Ioo 0 B.width ∧ B.edge j u ∉ insert (B.edge i t) H) =
        fun j u => (u ∈ Ioo 0 B.width ∧ B.edge j u ∉ H) ∧ (j, u) ≠ (i, t) := by
      funext j u
      apply propext
      simp only [Finset.mem_insert, not_or]
      constructor
      · rintro ⟨hu, ne, free⟩
        exact ⟨⟨hu, free⟩, by rintro ⟨rfl, rfl⟩; exact ne rfl⟩
      · rintro ⟨⟨hu, free⟩, ne⟩
        refine ⟨hu, ?_, free⟩
        intro same
        obtain rfl := B.disjoint hu ht same
        exact ne (Prod.ext rfl (B.inj _ same))
    rwa [eq]

theorem gaps (J : IncidenceGeometry I) :
    ∃ G : Finset (Band (Fin n)), Band.Cover (B.regular J) G ∧
      G.card + (splitTips J c).card = n + (J.junctions c).card := by
  obtain ⟨G, cov, num⟩ := B.cut (flatJunctions J c) (by
    intro z hz
    obtain ⟨mem, nc⟩ := Finset.mem_filter.mp hz
    exact ⟨((J.junctionExact _ _).mp mem).1, nc⟩)
  refine ⟨G, ?_, by have := junction_partition J c; omega⟩
  have eq : B.regular J =
      fun i t => t ∈ Ioo 0 B.width ∧ B.edge i t ∉ flatJunctions J c := by
    funext i t
    by_cases h : t ∈ Ioo 0 B.width
    · simp [regular, flatJunctions, h, (B.inside _ _ h).2]
    · simp [regular, h]
  rwa [eq]

def arc (g : Band (Fin n)) := B.edge g.label '' Icc g.lo g.hi

theorem ends {J : IncidenceGeometry I} {g : Band (Fin n)} (h : Band.Gap (B.regular J) g) :
    ∀ t, t = g.lo ∨ t = g.hi → OuterCorner c (B.edge g.label t) ∨
      B.edge g.label t ∈ J.junctions c := by
  have sub : Ioo g.lo g.hi ⊆ Ioo 0 B.width := fun _ m => (h.filled _ m.1 m.2).1
  have cl := closure_mono sub
  rw [closure_Ioo h.positive.ne, closure_Ioo B.pos.ne] at cl
  intro t ht
  have bd : t ∈ Icc 0 B.width := cl (by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, h.positive.le⟩
    · exact ⟨h.positive.le, le_rfl⟩)
  rcases bd.1.eq_or_lt with e | l
  · exact .inl (e ▸ (B.tips _).1)
  rcases bd.2.eq_or_lt with e | r
  · exact .inl (e.symm ▸ (B.tips _).2)
  right
  by_contra free
  have mem : B.regular J g.label t := ⟨⟨l, r⟩, free⟩
  rcases ht with rfl | rfl
  · exact h.left mem
  · exact h.right mem

end Sides
end CurvedDudeney.Direct.Carrier
