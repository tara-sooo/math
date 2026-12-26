import RegularJordan.ActualSlots

/-! # The exact residual boundary and the number of rectangles

A closed middle is used to mark each owner. Only its open part is
deleted. At either endpoint exactly one closed surviving slot remains.
There are two marked endpoints per deleted interval and per surviving
rectangle. If an owner is uncut, retain one whole circle separately.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.MiddleSlots
open Set CurvedDudeney
open scoped Classical
variable {J : Type} {C : Set Plane} {mid : J → Set Plane} {l r : J → Plane}

def residue (C : Set Plane) (mid : J → Set Plane) (l r : J → Plane) :=
  C \ ⋃ j, mid j \ {l j,r j}

namespace CutOwner
variable (a : CutOwner C mid l r)

abbrev Live := Slot mid (fun k => (a.edge k).carrier)

instance liveFinite : Finite a.Live := Finite.of_injective _ Subtype.val_injective

theorem marked_iff (v : a.Live) {x : Plane} (hx : x ∈ (a.edge v.val).carrier) :
    x ∈ marks l r ↔ x = (a.edge v.val).start ∨ x = (a.edge v.val).finish := by
  constructor
  · intro hm
    by_contra hn
    exact disjoint_left.mp (a.trim v.val) ⟨hx,hn⟩ hm
  · rintro (rfl|rfl)
    · exact (a.ends v.val).1
    · exact (a.ends v.val).2

theorem live_union (am : ∀ j, Schoenflies.IsArcBetween (mid j) (l j) (r j))
    (apart : ∀ i j, i ≠ j → Disjoint (mid i) (mid j)) :
    (⋃ v : a.Live, (a.edge v.val).carrier) = residue C mid l r := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv⟩ := mem_iUnion.mp hx
    refine ⟨a.sub v.val hv,?_⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have hm : x ∉ marks l r := disjoint_left.mp (open_middle_unmarked am apart j) hj
    obtain ⟨k,hk,_⟩ := a.recover j
    have ne : k ≠ v.val := fun e => v.property ⟨j,(congrArg (fun z => (a.edge z).carrier) e.symm).trans hk⟩
    apply disjoint_left.mp (a.sep k _ ne) _ hv
    refine ⟨hk.ge hj.1,?_⟩
    rintro (h|h)
    · exact hm (h ▸ (a.ends k).1)
    · exact hm (h ▸ (a.ends k).2)
  · rintro ⟨hC,hfree⟩
    apply mem_iUnion.mpr
    by_cases hm : x ∈ marks l r
    · exact (a.survivor x hm).exists
    obtain ⟨k,hk⟩ := a.cover x hC
    have hkeep : ¬ removed mid (fun i => (a.edge i).carrier) k := by
      rintro ⟨j,hj⟩
      exact hfree (mem_iUnion.mpr ⟨j,hj.le hk,fun h => hm (marks_spec.mpr ⟨j,h⟩)⟩)
    exact ⟨⟨k,hkeep⟩,hk⟩

theorem end_matching (am : ∀ j, Schoenflies.IsArcBetween (mid j) (l j) (r j))
    (ne : ∀ j, l j ≠ r j) (apart : ∀ i j, i ≠ j → Disjoint (mid i) (mid j)) :
    Nonempty ((a.Live × Bool) ≃ (J × Bool)) := by
  have pair (j : J) : l j ∈ marks l r ∧ r j ∈ marks l r :=
    ⟨marks_spec.mpr ⟨j,Or.inl rfl⟩,marks_spec.mpr ⟨j,Or.inr rfl⟩⟩
  have one (x : Plane) (hx : x ∈ marks l r) : ∃! j, x = l j ∨ x = r j := by
    obtain ⟨j,hj⟩ := marks_spec.mp hx
    have atj : x ∈ mid j := hj.elim (fun h => h ▸ (am j).left_mem) (fun h => h ▸ (am j).right_mem)
    refine ⟨j,hj,fun k hk => (unique_middle_at am apart hx).unique ?_ atj⟩
    exact hk.elim (fun h => h ▸ (am k).left_mem) (fun h => h ▸ (am k).right_mem)
  obtain ⟨removedEnds⟩ := end_equiv l r ne pair one
  have other (x : Plane) (hx : x ∈ marks l r) :
      ∃! v : a.Live, x = (a.edge v.val).start ∨ x = (a.edge v.val).finish := by
    obtain ⟨v,hv,uv⟩ := a.survivor x hx
    refine ⟨v,(a.marked_iff v hv).mp hx,?_⟩
    rintro w (h|h)
    · subst x; exact uv w (Alpha.arc_start_mem _)
    · subst x; exact uv w (Alpha.arc_finish_mem _)
  obtain ⟨liveEnds⟩ := end_equiv (fun v : a.Live => (a.edge v.val).start)
    (fun v => (a.edge v.val).finish) (fun v => Alpha.arc_start_ne_finish _)
    (fun v => a.ends v.val) other
  exact ⟨liveEnds.trans removedEnds.symm⟩

theorem count_eq [Finite J] (am : ∀ j, Schoenflies.IsArcBetween (mid j) (l j) (r j))
    (ne : ∀ j, l j ≠ r j) (apart : ∀ i j, i ≠ j → Disjoint (mid i) (mid j)) :
    Nat.card a.Live = Nat.card J := by
  obtain ⟨e⟩ := a.end_matching am ne apart
  letI := Fintype.ofFinite a.Live
  letI := Fintype.ofFinite J
  have h := Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_bool] at h
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega

#print axioms live_union
#print axioms count_eq
end CutOwner
end RegularJordan.MiddleSlots

namespace RegularJordan.ActualSlots
open Set CurvedDudeney RegularPolygonJordan.Dynamics MiddleSlots
open scoped Classical

variable {X Y : Set Plane} {D : Dissection X Y 3}

def remaining (d : System D) (i : Fin 3) :=
  residue (frontier (D.pieces i)) (mid d i) (l d i) (r d i)

/-- Use a finite ordinal for both kinds of owner. The shape distinguishes
a whole circle from a single remaining arc even when both counts are one. -/
structure Parts (d : System D) (i : Fin 3) where
  count : ℕ
  part : Fin count → Set Plane
  closed : ∀ j, IsClosed (part j)
  connected : ∀ j, IsConnected (part j)
  apart : ∀ j k, j ≠ k → Disjoint (part j) (part k)
  cover : (⋃ j, part j) = remaining d i
  whole : IsEmpty (Index d i) → count = 1 ∧ ∀ j, part j = frontier (D.pieces i)
  cut : Nonempty (Index d i) → count = Nat.card (Index d i) ∧
    ∀ j, ∃ a : Arc, part j = a.carrier ∧ a.start ∈ marks (l d i) (r d i) ∧
      a.finish ∈ marks (l d i) (r d i) ∧ Disjoint (Beta.arcOpen a) (marks (l d i) (r d i))

theorem parts_exist (d : System D) (i : Fin 3) : Nonempty (Parts d i) := by
  rcases isEmpty_or_nonempty (Index d i) with he|hn
  · have hc := (Alpha.jordanCurve_iff_upstream.mp
      (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2).isConnected
    refine ⟨⟨1,fun _ => frontier (D.pieces i),fun _ => isClosed_frontier,fun _ => hc,
      fun j k ne => (ne (Subsingleton.elim j k)).elim,?_,fun _ => ⟨rfl,fun _ => rfl⟩,?_⟩⟩
    · ext x
      rw [mem_iUnion]
      constructor
      · rintro ⟨_,hx⟩
        exact ⟨hx,fun h => by
          obtain ⟨j,_⟩ := mem_iUnion.mp h
          exact he.false j⟩
      · exact fun h => ⟨0,h.1⟩
    · rintro ⟨j⟩
      exact (he.false j).elim
  · obtain ⟨a⟩ := exists_subdivision d i
    obtain ⟨am,ne,_,apart⟩ := Visit.family d i
    letI := Fintype.ofFinite a.Live
    let e := (Fintype.equivFin a.Live).symm
    let E := fun j => a.edge (e j).val
    refine ⟨⟨_,fun j => (E j).carrier,fun j => (Alpha.arc_upstream (E j)).isArc.isClosed,
      fun j => (Alpha.arc_upstream (E j)).isArc.isConnected,?_,?_,?_,?_⟩⟩
    · exact fun j k njk => a.slots_disjoint _ _ (e.injective.ne njk)
    · change (⋃ j, (E j).carrier) = residue _ _ _ _
      rw [← a.live_union am apart]
      exact e.surjective.iUnion_comp (fun v : a.Live => (a.edge v.val).carrier)
    · exact fun h => (h.false hn.some).elim
    · intro _
      refine ⟨?_,fun j => ⟨E j,rfl,(a.ends _).1,(a.ends _).2,a.trim _⟩⟩
      rw [← Nat.card_eq_fintype_card]
      exact a.count_eq am ne apart

def parts (d : System D) (i : Fin 3) := Classical.choice (parts_exist d i)

abbrev Pieces (d : System D) := Σ i : Fin 3, Fin (parts d i).count
def carrier {d : System D} (p : Pieces d) := (parts d p.1).part p.2

theorem unique_piece (d : System D) (i : Fin 3) (x : Plane) :
    x ∈ remaining d i ↔ ∃! j, x ∈ (parts d i).part j := by
  rw [← (parts d i).cover,mem_iUnion]
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j,hj,fun k hk => ?_⟩
    by_contra ne
    exact disjoint_left.mp ((parts d i).apart k j ne) hk hj
  · exact fun h => h.exists

#print axioms parts_exist
#print axioms unique_piece
end RegularJordan.ActualSlots
