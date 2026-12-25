import audit.GapChecker
import Mathlib.Logic.Relation
import Mathlib.Data.Real.Basic

/-! Two actual inputs to the final finite checker. A connected boundary walk
cannot be trapped in a proper set of one or two occurrences. Two equally long
ends of each return band give equality of the total length on isolated classes
of complete sides. Neither input refers to a rejection bit or checker output. -/
namespace CurvedJ3.GapGeometry

/-- A path leaving any community witnesses an edge leaving that community. -/
theorem path_exit {α : Type*} {E : α → α → Prop} {i y : α} {P : α → Prop}
    (h : Relation.ReflTransGen E i y) (hi : P i) (hy : ¬P y) :
    ∃ x z, P x ∧ E x z ∧ ¬P z := by
  induction h with
  | refl => exact (hy hi).elim
  | @tail b c _ he ih =>
    by_cases hb : P b
    · exact ⟨b,c,hb,he,hy⟩
    · exact ih hb

/-- `rw` is the full side which contains an interval. Both ends of every
matched pair are included in the accounting; no cardinality assumptions. -/
def sideMass (rw : Nat → Nat) (len : Nat → ℝ) (u : Nat) : List (Nat × Nat) → ℝ
  | [] => 0
  | (i,j)::rest => (if rw i=u then len i else 0) +
                     (if rw j=u then len j else 0) + sideMass rw len u rest

def meets (rw : Nat → Nat) (ps : List (Nat × Nat)) (u v : Nat) : Prop :=
  ∃ i j, (i,j)∈ps ∧ ((rw i=u ∧ rw j=v) ∨ (rw i=v ∧ rw j=u))

theorem meets_symm {rw ps u v} (h : meets rw ps u v) : meets rw ps v u := by
  obtain ⟨i,j,h,h'⟩ := h
  exact ⟨i,j,h,h'.symm⟩

/-- A single source side versus one or two full targets is ruled out by
`A ≠ B` and `A ≠ B+B`. No irrational ratio or cyclotomic field is used. -/
theorem side_mass_transfer {rw : Nat → Nat} {len : Nat → ℝ} (ps : List (Nat × Nat))
    {u : Nat} {T : Nat → Prop} [DecidablePred T]
    (hL : ∀ i j, (i,j)∈ps → len i = len j)
    (hclose : ∀ v, meets rw ps u v → T v)
    (hback : ∀ v, T v → ∀ z, meets rw ps v z → z=u) :
    sideMass rw len u ps = ((ps.flatMap fun p => [p.1,p.2]).map
      (fun i => if T (rw i) then len i else 0)).sum := by
  induction ps with
  | nil => simp [sideMass]
  | cons p ps ih =>
    rcases p with ⟨i,j⟩
    have cp : (i,j)∈(i,j)::ps := by simp
    have inc {a b} (h : meets rw ps a b) : meets rw ((i,j)::ps) a b := by
      obtain ⟨x,y,h,e⟩ := h; exact ⟨x,y,by simp [h],e⟩
    have htail := ih (fun x y hp => hL x y (by simp [hp]))
      (fun x hx => hclose x (inc hx)) (fun x ht y hy => hback x ht y (inc hy))
    have comm : meets rw ((i,j)::ps) (rw i) (rw j) := ⟨i,j,cp,Or.inl ⟨rfl,rfl⟩⟩
    have lr : rw i=u ↔ T (rw j) := ⟨fun h => hclose _ (h ▸ comm),
      fun h => hback _ h _ (meets_symm comm)⟩
    have rl : rw j=u ↔ T (rw i) := ⟨fun h => hclose _ (h ▸ meets_symm comm),
      fun h => hback _ h _ comm⟩
    simp only [sideMass,htail,List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_cons,List.sum_cons]
    simp only [lr,rl,hL i j cp]; ac_rfl

private theorem mass_eq_filter (rw : Nat → Nat) (len : Nat → ℝ) (u : Nat)
    (ps : List (Nat × Nat)) : sideMass rw len u ps =
    ((ps.flatMap fun p => [p.1,p.2]).map (fun i => if rw i=u then len i else 0)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨i,j⟩; simp [sideMass,ih,add_assoc]

private theorem mass_two {rw : Nat → Nat} {len : Nat → ℝ} {v w : Nat} (h : v≠w)
    (xs : List Nat) :
    (xs.map fun i => if rw i=v ∨ rw i=w then len i else 0).sum =
    (xs.map fun i => if rw i=v then len i else 0).sum +
    (xs.map fun i => if rw i=w then len i else 0).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons, ih]
    by_cases hv : rw i=v <;> by_cases hw : rw i=w
    · exact (h (hv.symm.trans hw)).elim
    all_goals simp [hv,hw,h,Ne.symm h] <;> ac_rfl

theorem cannot_close_one {rw : Nat → Nat} {len : Nat → ℝ} {ps : List (Nat × Nat)}
    {u v : Nat} {A B : ℝ} (hn : A≠B) (hu : sideMass rw len u ps=A)
    (hv : sideMass rw len v ps=B) (hp : ∀ i j, (i,j)∈ps → len i=len j)
    (hf : ∀ z, meets rw ps u z → z=v) (hb : ∀ z, meets rw ps v z → z=u) : False := by
  have h := side_mass_transfer (T:=fun z => z=v) ps hp hf
    (fun z hz => hz ▸ hb)
  simpa [← mass_eq_filter,hu,hv,hn] using h

theorem cannot_close_two {rw : Nat → Nat} {len : Nat → ℝ} {ps : List (Nat × Nat)}
    {u v w : Nat} {A B : ℝ} (hne : v≠w) (hn : A≠B+B) (hu : sideMass rw len u ps=A)
    (hv : sideMass rw len v ps=B) (hw : sideMass rw len w ps=B)
    (hp : ∀ i j, (i,j)∈ps → len i=len j)
    (hf : ∀ z, meets rw ps u z → z=v ∨ z=w)
    (hb : ∀ z, z=v ∨ z=w → ∀ t, meets rw ps z t → t=u) : False := by
  have h := side_mass_transfer (T:=fun z => z=v ∨ z=w) ps hp hf hb
  rw [mass_two hne _,← mass_eq_filter,← mass_eq_filter,hu,hv,hw] at h
  exact hn h
end CurvedJ3.GapGeometry
