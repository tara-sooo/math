import CurvedJ3.CellLedger
/-!
# Kernel-checked integer separation certificates

Each list entry below gives integer multipliers for the counts (r,v,p,q).
The row inequalities and all global contradictions are proved from the actual
integer hypotheses in Lean, without a trusted solver or arithmetic oracle.
-/
namespace CurvedJ3.CellLedger

/-- A linear inequality with an extra nonnegative charge for a negative cell. -/
private structure Cut where
  d : ℕ
  R : ℤ
  V : ℤ
  P : ℤ
  Q : ℤ

private def Cut.weight (c : Cut) (r v p q : ℕ) : ℤ :=
  c.R*r+c.V*v+c.P*p+c.Q*q

private def Meets (m n b : ℕ) (c : Cut) : Prop :=
  (∀ a : Cell, Valid m n a → a.r≤m → a.v≤n → a.p≤b → a.q≤b →
    (if BoundaryCount a < Resource a then (c.d:ℤ) else 0) ≤ c.weight a.r a.v a.p a.q)
    ∧ c.weight m n b b < (c.d:ℤ)

private theorem total_member (f : Cell → ℕ) {a : Cell} {L : List Cell}
    (ha : a ∈ L) : f a ≤ total f L := by
  induction L with
  | nil => simp at ha
  | cons b l ih =>
    simp only [total_cons]
    rcases List.mem_cons.mp ha with he | he
    · subst b; omega
    · have := ih he; omega

private theorem weight_sum (L : List Cell) (c : Cut) :
    (L.map (fun a => c.weight a.r a.v a.p a.q)).sum =
      c.weight (total Cell.r L) (total Cell.v L) (total Cell.p L) (total Cell.q L) := by
  induction L with
  | nil => simp [Cut.weight]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,total_cons]
    rw [ih]
    simp only [Cut.weight,Nat.cast_add]
    ring

private theorem negSum {c : Cut} {L : List Cell}
    (hrow : ∀ a ∈ L, (if BoundaryCount a < Resource a then (c.d:ℤ) else 0)
                    ≤ c.weight a.r a.v a.p a.q) :
    (if ∃ a ∈ L, BoundaryCount a < Resource a then (c.d:ℤ) else 0)
      ≤ (L.map (fun a => c.weight a.r a.v a.p a.q)).sum := by
  classical
  induction L with
  | nil => simp
  | cons a l ih =>
    have h := hrow a (by simp)
    have h' := ih (fun x hx => hrow x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons]
    by_cases ha : BoundaryCount a < Resource a <;>
      by_cases hl : ∃ x ∈ l, BoundaryCount x < Resource x <;>
      simp [ha, hl] at h h' ⊢ <;> omega

private theorem noWitness_of_cut {m n b : ℕ} {L : List Cell} {c : Cut}
    (h : Meets m n b c) (hval : ∀ a ∈ L, Valid m n a)
    (hr : total Cell.r L=m) (hv : total Cell.v L=n)
    (hp : total Cell.p L=b) (hq : total Cell.q L=b)
    (hn : ∃ a ∈ L, Negative a) : False := by
  classical
  have e := negSum (c:=c) (L:=L) (fun a ha => h.1 a (hval a ha)
    (hr ▸ total_member Cell.r ha) (hv ▸ total_member Cell.v ha)
    (hp ▸ total_member Cell.p ha) (hq ▸ total_member Cell.q ha))
  change (∃ a ∈ L, BoundaryCount a < Resource a) at hn
  rw [if_pos hn,weight_sum,hr,hv,hp,hq] at e
  exact (not_lt_of_ge e) h.2

private def rowCheck (m n b : ℕ) (c : Cut) : Bool :=
  (List.range (m+1)).all (fun r =>
  (List.range (n+1)).all (fun v =>
  (List.range (b+1)).all (fun p =>
  (List.range (b+1)).all (fun q =>
  if p*(m*n)+2*r*n=q*(m*n)+2*v*m then
    (List.range (2*b+3)).all (fun w =>
      decide ((r+v+w ≤ p+q+2 ∧ (r+v+w)%2=(p+q)%2 ∧ 0<r+v+w ∧
        (r+v=0 → r+v+w≤p+q)) →
        (if r+v+w<p+q then (c.d:ℤ) else 0) ≤ c.weight r v p q))
  else true))))

private theorem checkedCut {m n b : ℕ} {c : Cut}
    (h : rowCheck m n b c = true) (hglobal : c.weight m n b b < (c.d:ℤ)) :
    Meets m n b c := by
  refine ⟨?_,hglobal⟩
  intro a hv hr hn hp hq
  have t := List.all_eq_true.mp h a.r (List.mem_range.mpr (by omega))
  have t := List.all_eq_true.mp t a.v (List.mem_range.mpr (by omega))
  have t := List.all_eq_true.mp t a.p (List.mem_range.mpr (by omega))
  have t := List.all_eq_true.mp t a.q (List.mem_range.mpr (by omega))
  have e : a.p*(m*n)+2*a.r*n=a.q*(m*n)+2*a.v*m := hv.angle
  rw [if_pos e] at t
  have hw : a.w < 2*b+3 := by have := hv.bound; unfold BoundaryCount Resource at this; omega
  have t := of_decide_eq_true (List.all_eq_true.mp t a.w (List.mem_range.mpr hw))
  exact t ⟨hv.bound,hv.parity,hv.visit,hv.tipFree⟩


/-- Only these side count pairs can survive the integer local identities
with a negative-Euler component. This is not a claim that any such geometry
exists. -/
def Exceptional (m n b : ℕ) : Prop :=
  b=4 ∧ ((m=3 ∧ n=4) ∨ (m=3 ∧ n=6) ∨ (m=4 ∧ n=6))

private instance (m n b : ℕ) : Decidable (Exceptional m n b) :=
  inferInstanceAs (Decidable (b=4 ∧ ((m=3 ∧ n=4) ∨ (m=3 ∧ n=6) ∨ (m=4 ∧ n=6))))

private def chosenCut : ℕ → ℕ → Cut
  | 3, 4 => ⟨6, -2, 0, 0, 3⟩
  | 3, 5 => ⟨30, -10, -3, 0, 15⟩
  | 3, 6 => ⟨4, -1, 0, 0, 2⟩
  | 3, 7 => ⟨14, 0, -4, 7, 0⟩
  | 3, 8 => ⟨6, -4, 0, -3, 6⟩
  | 3, 9 => ⟨6, 0, -1, 0, 3⟩
  | 3, 10 => ⟨6, -4, 0, -3, 6⟩
  | 3, 11 => ⟨0, 0, -1, 0, 0⟩
  | 3, 12 => ⟨0, 0, -1, 2, 0⟩
  | 3, 13 => ⟨0, 0, -1, 0, 0⟩
  | 3, 14 => ⟨0, 0, -3, 7, 0⟩
  | 3, 15 => ⟨0, 0, -2, 5, 0⟩
  | 3, 16 => ⟨0, 0, -1, 2, 0⟩
  | 3, 17 => ⟨0, 0, -1, 0, 0⟩
  | 3, 18 => ⟨0, 0, -1, 3, 0⟩
  | 3, 19 => ⟨0, 0, -1, 0, 0⟩
  | 4, 5 => ⟨20, -5, -2, 0, 10⟩
  | 4, 6 => ⟨4, -1, 0, 0, 2⟩
  | 4, 7 => ⟨14, 0, -4, 7, 0⟩
  | 4, 8 => ⟨8, -2, -1, 0, 4⟩
  | 4, 9 => ⟨0, 0, -1, 0, 0⟩
  | 4, 10 => ⟨20, -5, -2, 0, 10⟩
  | 4, 11 => ⟨0, 0, -1, 0, 0⟩
  | 4, 12 => ⟨6, 0, -1, 0, 3⟩
  | 4, 13 => ⟨0, 0, -1, 0, 0⟩
  | 4, 14 => ⟨0, 0, -3, 7, 0⟩
  | 4, 15 => ⟨0, 0, -1, 0, 0⟩
  | 4, 16 => ⟨0, 0, -1, 2, 0⟩
  | 4, 17 => ⟨0, 0, -1, 0, 0⟩
  | 4, 18 => ⟨0, 0, -4, 9, 0⟩
  | 5, 6 => ⟨30, -3, -5, 15, 0⟩
  | 5, 7 => ⟨0, 0, -10, 21, -7⟩
  | 5, 8 => ⟨0, -2, -5, 10, 0⟩
  | 5, 9 => ⟨0, 0, -1, 0, 0⟩
  | 5, 10 => ⟨0, -3, -1, 0, 5⟩
  | 5, 11 => ⟨0, 0, -1, 0, 0⟩
  | 5, 12 => ⟨0, -2, -5, 10, 0⟩
  | 5, 13 => ⟨0, 0, -1, 0, 0⟩
  | 5, 14 => ⟨0, -7, -15, 35, 0⟩
  | 5, 15 => ⟨0, -3, -4, 15, 0⟩
  | 5, 16 => ⟨0, 0, -1, 2, 0⟩
  | 5, 17 => ⟨0, 0, -1, 0, 0⟩
  | 6, 7 => ⟨14, 0, -4, 7, 0⟩
  | 6, 8 => ⟨24, -4, -3, 0, 12⟩
  | 6, 9 => ⟨0, 0, -1, 2, 0⟩
  | 6, 10 => ⟨30, -5, -3, 0, 15⟩
  | 6, 11 => ⟨0, 0, -1, 0, 0⟩
  | 6, 12 => ⟨0, 0, -1, 2, 0⟩
  | 6, 13 => ⟨0, 0, -1, 0, 0⟩
  | 6, 14 => ⟨0, 0, -3, 7, 0⟩
  | 6, 15 => ⟨0, 0, -3, 5, 0⟩
  | 6, 16 => ⟨0, 0, -1, 2, 0⟩
  | 7, 8 => ⟨0, -16, -7, 0, 28⟩
  | 7, 9 => ⟨0, 0, -1, 0, 0⟩
  | 7, 10 => ⟨0, -20, -7, 0, 35⟩
  | 7, 11 => ⟨0, 0, -1, 0, 0⟩
  | 7, 12 => ⟨0, -12, -7, 0, 21⟩
  | 7, 13 => ⟨0, 0, -1, 0, 0⟩
  | 7, 14 => ⟨0, -1, -3, 7, 0⟩
  | 7, 15 => ⟨0, 0, -1, 0, 0⟩
  | 8, 9 => ⟨0, 0, -1, 0, 0⟩
  | 8, 10 => ⟨0, 0, -3, 10, -5⟩
  | 8, 11 => ⟨0, 0, -1, 0, 0⟩
  | 8, 12 => ⟨0, 0, -1, 2, 0⟩
  | 8, 13 => ⟨0, 0, -1, 0, 0⟩
  | 8, 14 => ⟨0, 0, -3, 7, 0⟩
  | 9, 10 => ⟨0, -1, 0, 0, 0⟩
  | 9, 11 => ⟨0, -1, 0, 0, 0⟩
  | 9, 12 => ⟨0, -1, 0, 2, 0⟩
  | 9, 13 => ⟨0, -1, 0, 0, 0⟩
  | 10, 11 => ⟨0, 0, -1, 0, 0⟩
  | 10, 12 => ⟨0, 0, -1, 2, 0⟩
  | _,_ => ⟨0,0,0,0,0⟩

private def checkEntry (m n b : ℕ) : Bool :=
  if 3≤m ∧ m<n ∧ m+n≤22 then
    if Exceptional m n b then true else
      let c := chosenCut m n
      rowCheck m n b c && decide (c.weight m n b b < (c.d:ℤ))
  else true

private def band (m : ℕ) : Bool :=
  (List.range 20).all (fun n => ([2,4] : List ℕ).all (fun b => checkEntry m n b))

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
private theorem band3 : band 3 = true := by rfl
private theorem band4 : band 4 = true := by rfl
private theorem band5 : band 5 = true := by rfl
private theorem band6 : band 6 = true := by rfl
private theorem band7 : band 7 = true := by rfl
private theorem band8 : band 8 = true := by rfl
private theorem band9 : band 9 = true := by rfl
private theorem band10 : band 10 = true := by rfl

theorem negative_only_three_pairs {m n b : ℕ} (hm : 3≤m) (hmn : m<n)
    (hb : b=2 ∨ b=4) (L : List Cell) (hval : ∀ a ∈ L, Valid m n a)
    (hr : total Cell.r L=m) (hv : total Cell.v L=n)
    (hp : total Cell.p L=b) (hq : total Cell.q L=b)
    (hn : ∃ a ∈ L, Negative a) : Exceptional m n b := by
  have hs := sideSum_le_22 hm hmn L hval hr hv (by omega) (by omega) hn
  have hBand : band m = true := by
    rcases (show m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 from by omega)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact band3
    · exact band4
    · exact band5
    · exact band6
    · exact band7
    · exact band8
    · exact band9
    · exact band10
  have F := List.all_eq_true.mp hBand n (List.mem_range.mpr (by omega))
  have hbmem : b ∈ ([2,4] : List ℕ) := by rcases hb with rfl|rfl <;> simp
  have E := List.all_eq_true.mp F b hbmem
  by_contra hne
  unfold checkEntry at E
  rw [if_pos ⟨hm,hmn,hs⟩,if_neg hne] at E
  have H := Bool.and_eq_true_iff.mp E
  exact noWitness_of_cut (checkedCut H.1 (of_decide_eq_true H.2)) hval hr hv hp hq hn

end CurvedJ3.CellLedger
