import RegularJordan.ActualComponent
import RegularJordan.ActualRectangles

/-! # End incidence on one connected component of the remaining slots

The same numbered residual rectangles are used on both levels. The
physical locations and their classification as rim or interior are
computed afresh on each level. No common subdivision is required.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Rect
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

abbrev Selected (p : Pieces d) := {a : R d // linked p a.1}
abbrev Ends (p : Pieces d) := Selected p × Bool

def full (p : Pieces d) (a : Ends p) : R d × Bool := (a.1.val,a.2)
def coord (p : Pieces d) (b : Bool) (a : Ends p) := position d (point b (full p a))
def read (p : Pieces d) (b : Bool) (a : Ends p) := occurrences d b (full p a)

theorem read_injective (p : Pieces d) (b : Bool) : Injective (read p b) := by
  intro a c h
  have e : full p a = full p c := (occurrences d b).injective h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun z : R d × Bool => z.2) e)

theorem read_pos (p : Pieces d) (b : Bool) (a : Ends p) :
    Flags.pos (read p b a) = coord p b a := exact_pos b (full p a)

/-- At a paired endpoint we remain in the prescribed component, by
an actual same-level contact. This is the step that permits restriction. -/
theorem mate_lift (p : Pieces d) (b : Bool) (a : Ends p) :
    ∃ c : Ends p, read p b c = Flags.mate (read p b a) := by
  let u := Flags.mate (read p b a)
  let c := (occurrences d b).symm u
  have he : occurrences d b c = u := (occurrences d b).apply_symm_apply u
  have hx : site (point b (full p a)) = site (point b c) := by
    refine Prod.ext rfl ?_
    change position d (point b (full p a)) = position d (point b c)
    rw [← exact_pos,← exact_pos,he]
    rfl
  have hh : linked p c.1.1 :=
    extend (a := point b (full p a)) (c := point b c) a.1.2 hx
  exact ⟨(⟨c.1,hh⟩,c.2),he⟩

abbrev Interior (p : Pieces d) (b : Bool) :=
  Flags.Inner (coord p b) (frontier (Dynamics.host X Y b))
abbrev Rim (p : Pieces d) (b : Bool) :=
  Flags.Outer (coord p b) (frontier (Dynamics.host X Y b))

/-- No trim tip lies at an original meeting site. In particular the
non-rim tips counted as Interior really lie in the host interior. -/
theorem tip_location (p : Pieces d) (b : Bool) {x : Plane} (hx : x ∈ range (coord p b)) :
    x ∈ Dynamics.host X Y b ∧ x ∉ Physical.sites (d.cuts b) := by
  obtain ⟨a,rfl⟩ := hx
  rw [← read_pos]
  let u := read p b a
  let H := partition D u.1.1.1
  have hi := (H.closed u.1.1.2.1).closure_eq.le (frontier_subset_closure (state_frontier d u.1))
  have hy : Flags.pos u ∈ Dynamics.host X Y u.1.1.1 := H.subset_host _ hi
  have hn : Flags.pos u ∉ Physical.sites (d.cuts u.1.1.1) := (Flags.seam_step u).2
  rw [u.2.1] at hy hn
  exact ⟨hy,hn⟩

theorem inside_host (p : Pieces d) (b : Bool) (x : Interior p b) :
    Dynamics.ordinary d b x.1.1 := by
  obtain ⟨h,hx⟩ := tip_location p b x.1.2
  refine ⟨?_,hx⟩
  by_contra bad
  exact x.2 ⟨subset_closure h,bad⟩

theorem component_ends (p : Pieces d) (b : Bool) :
    ∃ e : Ends p ≃ ((Interior p b × Bool) ⊕ Rim p b),
      ∀ a, Flags.base (coord p b) (frontier (Dynamics.host X Y b)) (e a) = coord p b a := by
  choose s hs using mate_lift p b
  apply Flags.split_locations (coord p b) (frontier (Dynamics.host X Y b)) s
  · intro a
    rw [← (read_injective p b).eq_iff,hs,Flags.fixed,read_pos]
  · intro a c
    rw [← read_pos,← read_pos,Flags.location,← hs,
      (read_injective p b).eq_iff,(read_injective p b).eq_iff]

theorem twice_rectangles (p : Pieces d) (b : Bool) :
    2 * Nat.card (Selected p) = 2 * Nat.card (Interior p b) + Nat.card (Rim p b) := by
  obtain ⟨e,_⟩ := component_ends p b
  letI : Finite (range (coord p b)) := finite_range _
  letI := Fintype.ofFinite (Selected p)
  letI := Fintype.ofFinite (Interior p b)
  letI := Fintype.ofFinite (Rim p b)
  have h := Fintype.card_congr e
  simp only [Ends,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool] at h
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega

#print axioms tip_location
#print axioms inside_host
#print axioms component_ends
#print axioms twice_rectangles
end RegularJordan.ActualSlots.Rect

namespace RegularJordan.ActualSlots
open CurvedDudeney RegularPolygonJordan
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : Dynamics.System D}

abbrev Triple (p : Pieces d) (b : Bool) :=
  {x : ↥(Physical.innerSites (d.cuts b)) // contains p (b,x.1)}

def separate_levels (p : Pieces d) : InnerSites p ≃ Triple p false ⊕ Triple p true where
  toFun z := by
    obtain ⟨⟨⟨b,x⟩,hx⟩,h⟩ := z
    cases b
    · exact .inl ⟨⟨x,hx⟩,h⟩
    · exact .inr ⟨⟨x,hx⟩,h⟩
  invFun
    | .inl z => ⟨⟨(false,z.1.1),z.1.2⟩,z.2⟩
    | .inr z => ⟨⟨(true,z.1.1),z.1.2⟩,z.2⟩
  left_inv := by
    rintro ⟨⟨⟨b,x⟩,hx⟩,h⟩
    cases b <;> rfl
  right_inv := by
    rintro (⟨⟨x,hx⟩,h⟩|⟨⟨x,hx⟩,h⟩) <;> rfl

theorem local_charge_bound (p : Pieces d) :
    Nat.card (Cuts p) ≤ Nat.card (Triple p false) + Nat.card (Triple p true) := by
  apply (local_bound p).trans
  rw [Nat.card_congr (separate_levels p)]
  letI := Fintype.ofFinite (Triple p false)
  letI := Fintype.ofFinite (Triple p true)
  simp only [Nat.card_eq_fintype_card,Fintype.card_sum,le_refl]

/-- The input is the ordered-three obstruction of JordanReduction. These
two counts need only host convexity, so no side-count or scale restrictions
occur here. Additional finite marks can include the host vertices. -/
theorem regular_counts (m n : ℕ) (c u e v : ℂ) (marks : Bool → Finset Plane)
    (h : JordanDissectsInto (host c u m) (host e v n) 3) :
    ∃ (D : Dissection (host c u m) (host e v n) 3) (d : Dynamics.System D),
      Dynamics.Retains d marks ∧ ∀ p : Pieces d,
        Nat.card (Cuts p) ≤ Nat.card (Triple p false) + Nat.card (Triple p true) ∧
        ∀ b : Bool, 2 * Nat.card (Rect.Selected p) =
          2 * Nat.card (Rect.Interior p b) + Nat.card (Rect.Rim p b) := by
  obtain ⟨D⟩ := (dissection_iff _ _ _).mp h
  obtain ⟨d,hd⟩ := Dynamics.exists_marked_system (host_convex _ _ _) (host_convex _ _ _) D marks
  exact ⟨D,d,hd,fun p => ⟨local_charge_bound p,Rect.twice_rectangles p⟩⟩

#print axioms local_charge_bound
#print axioms regular_counts
end RegularJordan.ActualSlots
