import CurvedJ3.CellLedger

/-!
# Three small lists of possible negative-Euler ledgers

A row is a genuine component's integer counts, ordered as (r,v,p,q,w).
The checker tries a negative row first and enumerates the tails without any
assumption on their order. Only the displayed answer is taken modulo
permutation. Computation is by Lean kernel reduction, without an external proof oracle.
-/

namespace CurvedJ3.CellLedger

private def checked (a : Cell) : Bool :=
  decide (BoundaryCount a ≤ Resource a + 2 ∧
    BoundaryCount a % 2 = Resource a % 2 ∧
    0 < BoundaryCount a ∧ (a.r+a.v = 0 → BoundaryCount a ≤ Resource a))

private def rows (m n b : ℕ) : List Cell :=
  (List.range (m+1)).flatMap fun r =>
  (List.range (n+1)).flatMap fun v =>
  (List.range (b+1)).flatMap fun p =>
  (List.range (b+1)).flatMap fun q =>
  if p*(m*n)+2*r*n=q*(m*n)+2*v*m then
    ((List.range (2*b+3)).filter (fun w => checked ⟨r,v,p,q,w⟩)).map (fun w => ⟨r,v,p,q,w⟩)
  else []

private theorem row_mem {m n b : ℕ} {a : Cell} (h : Valid m n a)
    (hr : a.r≤m) (hv : a.v≤n) (hp : a.p≤b) (hq : a.q≤b) : a ∈ rows m n b := by
  apply List.mem_flatMap.mpr; refine ⟨a.r, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_flatMap.mpr; refine ⟨a.v, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_flatMap.mpr; refine ⟨a.p, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_flatMap.mpr; refine ⟨a.q, List.mem_range.mpr (by omega), ?_⟩
  have he : a.p*(m*n)+2*a.r*n = a.q*(m*n)+2*a.v*m := h.angle
  rw [if_pos he]
  apply List.mem_map.mpr; refine ⟨a.w,?_,rfl⟩
  apply List.mem_filter.mpr; constructor
  · apply List.mem_range.mpr
    have hh := h.bound
    unfold BoundaryCount Resource at hh
    omega
  · exact decide_eq_true ⟨h.bound,h.parity,h.visit,h.tipFree⟩

private def Fits (a : Cell) (r v p q : ℕ) : Prop := a.r≤r ∧ a.v≤v ∧ a.p≤p ∧ a.q≤q
private instance (a : Cell) (r v p q : ℕ) : Decidable (Fits a r v p q) :=
  inferInstanceAs (Decidable (a.r≤r ∧ a.v≤v ∧ a.p≤p ∧ a.q≤q))

private def tails (R : List Cell) : ℕ → ℕ → ℕ → ℕ → ℕ → List (List Cell)
  | 0,r,v,p,q => if r+v+p+q=0 then [[]] else []
  | fuel+1,r,v,p,q => if r+v+p+q=0 then [[]] else
    R.flatMap (fun a => if Fits a r v p q then
      (tails R fuel (r-a.r) (v-a.v) (p-a.p) (q-a.q)).map (List.cons a) else [])

private theorem eachPositive {m n : ℕ} {a : Cell} (h : Valid m n a) :
    0 < a.r+a.v+a.p+a.q := by
  have hb := h.visit
  have hf := h.tipFree
  simp only [BoundaryCount, Resource] at hb hf
  omega

private theorem length_le_mass {L : List Cell}
    (h : ∀ a ∈ L, 0 < a.r+a.v+a.p+a.q) :
    L.length ≤ total Cell.r L+total Cell.v L+total Cell.p L+total Cell.q L := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have hc := h a (by simp)
    have hx := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons,total_cons]
    omega

private theorem tails_complete (R : List Cell) (L : List Cell) (fuel : ℕ)
    (hrow : ∀ a ∈ L, a ∈ R) (hpos : ∀ a ∈ L, 0 < a.r+a.v+a.p+a.q)
    (hlen : L.length≤fuel) :
    L ∈ tails R fuel (total Cell.r L) (total Cell.v L) (total Cell.p L) (total Cell.q L) := by
  induction L generalizing fuel with
  | nil => cases fuel <;> simp [tails]
  | cons a l ih =>
    have hposA := hpos a (by simp)
    have hp := hrow a (by simp)
    cases fuel with
    | zero => simp at hlen
    | succ fuel =>
      simp only [total_cons,tails]
      rw [if_neg (by omega)]
      apply List.mem_flatMap.mpr; refine ⟨a,hp,?_⟩
      rw [if_pos (by unfold Fits; omega)]
      apply List.mem_map.mpr; refine ⟨l,?_,rfl⟩
      simpa using ih fuel (fun x hx => hrow x (by simp [hx]))
        (fun x hx => hpos x (by simp [hx])) (by simpa using hlen)

private def negLists (R : List Cell) (m n b : ℕ) : List (List Cell) :=
  R.flatMap fun a => if BoundaryCount a < Resource a ∧ Fits a m n b b then
    (tails R (m+n+b+b) (m-a.r) (n-a.v) (b-a.p) (b-a.q)).map (List.cons a)
    else []

private theorem perm_total {L K : List Cell} (f : Cell → ℕ) (h : L.Perm K) :
    total f L = total f K := (h.map f).sum_nat

private theorem member_total (f : Cell → ℕ) {a : Cell} {L : List Cell}
    (ha : a ∈ L) : f a ≤ total f L := by
  induction L with
  | nil => simp at ha
  | cons b l ih =>
    simp only [total_cons]
    rcases List.mem_cons.mp ha with he | he
    · subst b; omega
    · have := ih he; omega

private theorem reordered_in_search {m n b : ℕ} (L : List Cell)
    (hval : ∀ a ∈ L, Valid m n a)
    (hr : total Cell.r L=m) (hv : total Cell.v L=n)
    (hp : total Cell.p L=b) (hq : total Cell.q L=b)
    (hn : ∃ a ∈ L, Negative a) :
    ∃ K ∈ negLists (rows m n b) m n b, L.Perm K := by
  obtain ⟨a,ha,hna⟩ := hn
  have hall : ∀ x ∈ L, x ∈ rows m n b := fun x hx => row_mem (hval x hx)
    (hr ▸ member_total Cell.r hx) (hv ▸ member_total Cell.v hx)
    (hp ▸ member_total Cell.p hx) (hq ▸ member_total Cell.q hx)
  let K := L.erase a
  have hperm : L.Perm (a::K) := List.perm_cons_erase ha
  have hincl : ∀ x ∈ K, x ∈ L := fun x hx => hperm.mem_iff.mpr (by simp [hx])
  have hpos : ∀ x ∈ K, 0<x.r+x.v+x.p+x.q := fun x hx => eachPositive (hval x (hincl x hx))
  have pr := perm_total Cell.r hperm
  have pv := perm_total Cell.v hperm
  have pp := perm_total Cell.p hperm
  have pq := perm_total Cell.q hperm
  rw [hr,total_cons] at pr
  rw [hv,total_cons] at pv
  rw [hp,total_cons] at pp
  rw [hq,total_cons] at pq
  have er : m-a.r = total Cell.r K := by omega
  have ev : n-a.v = total Cell.v K := by omega
  have ep : b-a.p = total Cell.p K := by omega
  have eq : b-a.q = total Cell.q K := by omega
  have fit : Fits a m n b b := by unfold Fits; omega
  refine ⟨a::K,?_,hperm⟩
  apply List.mem_flatMap.mpr; refine ⟨a,hall a ha,?_⟩
  rw [if_pos ⟨hna,fit⟩]
  apply List.mem_map.mpr; refine ⟨K,?_,rfl⟩
  rw [er,ev,ep,eq]
  exact tails_complete _ K _ (fun x hx => hall x (hincl x hx)) hpos
    (by have h := length_le_mass hpos; omega)

private def coversOutput (actual answers : List (List Cell)) : Bool :=
  actual.all (fun a => answers.any (fun b => decide (a.Perm b)))

private theorem coversOutput_sound {m n b : ℕ} {answers : List (List Cell)}
    (hmatch : coversOutput (negLists (rows m n b) m n b) answers = true)
    (L : List Cell) (hval : ∀ a ∈ L, Valid m n a)
    (hr : total Cell.r L=m) (hv : total Cell.v L=n)
    (hp : total Cell.p L=b) (hq : total Cell.q L=b)
    (hn : ∃ a ∈ L, Negative a) :
    ∃ K ∈ answers, L.Perm K := by
  obtain ⟨K,hK,hperm⟩ := reordered_in_search L hval hr hv hp hq hn
  have h := List.all_eq_true.mp hmatch K hK
  obtain ⟨J,hJ,ht⟩ := List.any_eq_true.mp h
  exact ⟨J,hJ,hperm.trans (of_decide_eq_true ht)⟩

def table34 : List (List Cell) := [
  [⟨0,0,2,2,2⟩, ⟨0,2,1,0,1⟩, ⟨0,2,1,0,1⟩, ⟨3,0,0,2,1⟩],
  [⟨0,0,2,2,2⟩, ⟨0,2,1,0,1⟩, ⟨3,2,1,2,0⟩],
  [⟨0,0,2,2,2⟩, ⟨0,4,2,0,0⟩, ⟨3,0,0,2,1⟩],
  [⟨0,2,1,0,1⟩, ⟨0,2,1,0,1⟩, ⟨3,0,2,4,1⟩],
  [⟨0,2,1,0,1⟩, ⟨0,2,3,2,1⟩, ⟨3,0,0,2,1⟩],
  [⟨0,2,1,0,1⟩, ⟨3,2,3,4,0⟩],
  [⟨0,2,3,2,1⟩, ⟨3,2,1,2,0⟩],
  [⟨0,4,2,0,0⟩, ⟨3,0,2,4,1⟩],
  [⟨0,4,4,2,0⟩, ⟨3,0,0,2,1⟩]
]

private def rows34 : List Cell := [⟨0,0,1,1,2⟩, ⟨0,0,2,2,2⟩, ⟨0,0,2,2,4⟩, ⟨0,0,3,3,2⟩, ⟨0,0,3,3,4⟩, ⟨0,0,3,3,6⟩, ⟨0,0,4,4,2⟩, ⟨0,0,4,4,4⟩, ⟨0,0,4,4,6⟩, ⟨0,0,4,4,8⟩, ⟨0,2,1,0,1⟩, ⟨0,2,2,1,1⟩, ⟨0,2,2,1,3⟩, ⟨0,2,3,2,1⟩, ⟨0,2,3,2,3⟩, ⟨0,2,3,2,5⟩, ⟨0,2,4,3,1⟩, ⟨0,2,4,3,3⟩, ⟨0,2,4,3,5⟩, ⟨0,2,4,3,7⟩, ⟨0,4,2,0,0⟩, ⟨0,4,3,1,0⟩, ⟨0,4,3,1,2⟩, ⟨0,4,4,2,0⟩, ⟨0,4,4,2,2⟩, ⟨0,4,4,2,4⟩, ⟨3,0,0,2,1⟩, ⟨3,0,1,3,1⟩, ⟨3,0,1,3,3⟩, ⟨3,0,2,4,1⟩, ⟨3,0,2,4,3⟩, ⟨3,0,2,4,5⟩, ⟨3,2,1,2,0⟩, ⟨3,2,2,3,0⟩, ⟨3,2,2,3,2⟩, ⟨3,2,3,4,0⟩, ⟨3,2,3,4,2⟩, ⟨3,2,3,4,4⟩, ⟨3,4,3,3,1⟩, ⟨3,4,4,4,1⟩, ⟨3,4,4,4,3⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
private theorem rows34_eq : rows 3 4 4 = rows34 := by rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
private theorem check34 : coversOutput (negLists rows34 3 4 4) table34 = true := by rfl

theorem negative_cases_3_4 (L : List Cell) (hval : ∀ a ∈ L, Valid 3 4 a)
    (hr : total Cell.r L=3) (hv : total Cell.v L=4)
    (hp : total Cell.p L=4) (hq : total Cell.q L=4)
    (hn : ∃ a ∈ L, Negative a) :
    ∃ K ∈ table34, L.Perm K :=
  coversOutput_sound (by rw [rows34_eq]; exact check34) L hval hr hv hp hq hn

def table36 : List (List Cell) := [
  [⟨0,0,2,2,2⟩, ⟨0,3,1,0,0⟩, ⟨0,3,1,0,0⟩, ⟨3,0,0,2,1⟩],
  [⟨0,0,2,2,2⟩, ⟨0,3,1,0,0⟩, ⟨1,2,1,1,1⟩, ⟨2,1,0,1,0⟩],
  [⟨0,3,1,0,0⟩, ⟨0,3,1,0,0⟩, ⟨3,0,2,4,1⟩],
  [⟨0,3,1,0,0⟩, ⟨0,3,3,2,0⟩, ⟨3,0,0,2,1⟩],
  [⟨0,3,1,0,0⟩, ⟨1,2,1,1,1⟩, ⟨2,1,2,3,0⟩],
  [⟨0,3,1,0,0⟩, ⟨1,2,3,3,1⟩, ⟨2,1,0,1,0⟩],
  [⟨0,3,3,2,0⟩, ⟨1,2,1,1,1⟩, ⟨2,1,0,1,0⟩]
]

private def rows36 : List Cell := [⟨0,0,1,1,2⟩, ⟨0,0,2,2,2⟩, ⟨0,0,2,2,4⟩, ⟨0,0,3,3,2⟩, ⟨0,0,3,3,4⟩, ⟨0,0,3,3,6⟩, ⟨0,0,4,4,2⟩, ⟨0,0,4,4,4⟩, ⟨0,0,4,4,6⟩, ⟨0,0,4,4,8⟩, ⟨0,3,1,0,0⟩, ⟨0,3,2,1,0⟩, ⟨0,3,2,1,2⟩, ⟨0,3,3,2,0⟩, ⟨0,3,3,2,2⟩, ⟨0,3,3,2,4⟩, ⟨0,3,4,3,0⟩, ⟨0,3,4,3,2⟩, ⟨0,3,4,3,4⟩, ⟨0,3,4,3,6⟩, ⟨0,6,3,1,0⟩, ⟨0,6,4,2,0⟩, ⟨0,6,4,2,2⟩, ⟨1,2,1,1,1⟩, ⟨1,2,2,2,1⟩, ⟨1,2,2,2,3⟩, ⟨1,2,3,3,1⟩, ⟨1,2,3,3,3⟩, ⟨1,2,3,3,5⟩, ⟨1,2,4,4,1⟩, ⟨1,2,4,4,3⟩, ⟨1,2,4,4,5⟩, ⟨1,2,4,4,7⟩, ⟨1,5,3,2,1⟩, ⟨1,5,4,3,1⟩, ⟨1,5,4,3,3⟩, ⟨2,1,0,1,0⟩, ⟨2,1,1,2,0⟩, ⟨2,1,1,2,2⟩, ⟨2,1,2,3,0⟩, ⟨2,1,2,3,2⟩, ⟨2,1,2,3,4⟩, ⟨2,1,3,4,0⟩, ⟨2,1,3,4,2⟩, ⟨2,1,3,4,4⟩, ⟨2,1,3,4,6⟩, ⟨2,4,2,2,0⟩, ⟨2,4,3,3,0⟩, ⟨2,4,3,3,2⟩, ⟨2,4,4,4,0⟩, ⟨2,4,4,4,2⟩, ⟨2,4,4,4,4⟩, ⟨3,0,0,2,1⟩, ⟨3,0,1,3,1⟩, ⟨3,0,1,3,3⟩, ⟨3,0,2,4,1⟩, ⟨3,0,2,4,3⟩, ⟨3,0,2,4,5⟩, ⟨3,3,2,3,1⟩, ⟨3,3,3,4,1⟩, ⟨3,3,3,4,3⟩, ⟨3,6,4,4,1⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
private theorem rows36_eq : rows 3 6 4 = rows36 := by rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
private theorem check36 : coversOutput (negLists rows36 3 6 4) table36 = true := by rfl

theorem negative_cases_3_6 (L : List Cell) (hval : ∀ a ∈ L, Valid 3 6 a)
    (hr : total Cell.r L=3) (hv : total Cell.v L=6)
    (hp : total Cell.p L=4) (hq : total Cell.q L=4)
    (hn : ∃ a ∈ L, Negative a) :
    ∃ K ∈ table36, L.Perm K :=
  coversOutput_sound (by rw [rows36_eq]; exact check36) L hval hr hv hp hq hn

def table46 : List (List Cell) := [
  [⟨0,0,2,2,2⟩, ⟨0,3,1,0,0⟩, ⟨0,3,1,0,0⟩, ⟨2,0,0,1,1⟩, ⟨2,0,0,1,1⟩],
  [⟨0,0,2,2,2⟩, ⟨0,3,1,0,0⟩, ⟨0,3,1,0,0⟩, ⟨4,0,0,2,0⟩],
  [⟨0,3,1,0,0⟩, ⟨0,3,1,0,0⟩, ⟨2,0,0,1,1⟩, ⟨2,0,2,3,1⟩],
  [⟨0,3,1,0,0⟩, ⟨0,3,1,0,0⟩, ⟨4,0,2,4,0⟩],
  [⟨0,3,1,0,0⟩, ⟨0,3,3,2,0⟩, ⟨2,0,0,1,1⟩, ⟨2,0,0,1,1⟩],
  [⟨0,3,1,0,0⟩, ⟨0,3,3,2,0⟩, ⟨4,0,0,2,0⟩]
]

private def rows46 : List Cell := [⟨0,0,1,1,2⟩, ⟨0,0,2,2,2⟩, ⟨0,0,2,2,4⟩, ⟨0,0,3,3,2⟩, ⟨0,0,3,3,4⟩, ⟨0,0,3,3,6⟩, ⟨0,0,4,4,2⟩, ⟨0,0,4,4,4⟩, ⟨0,0,4,4,6⟩, ⟨0,0,4,4,8⟩, ⟨0,3,1,0,0⟩, ⟨0,3,2,1,0⟩, ⟨0,3,2,1,2⟩, ⟨0,3,3,2,0⟩, ⟨0,3,3,2,2⟩, ⟨0,3,3,2,4⟩, ⟨0,3,4,3,0⟩, ⟨0,3,4,3,2⟩, ⟨0,3,4,3,4⟩, ⟨0,3,4,3,6⟩, ⟨0,6,3,1,0⟩, ⟨0,6,4,2,0⟩, ⟨0,6,4,2,2⟩, ⟨2,0,0,1,1⟩, ⟨2,0,1,2,1⟩, ⟨2,0,1,2,3⟩, ⟨2,0,2,3,1⟩, ⟨2,0,2,3,3⟩, ⟨2,0,2,3,5⟩, ⟨2,0,3,4,1⟩, ⟨2,0,3,4,3⟩, ⟨2,0,3,4,5⟩, ⟨2,0,3,4,7⟩, ⟨2,3,2,2,1⟩, ⟨2,3,3,3,1⟩, ⟨2,3,3,3,3⟩, ⟨2,3,4,4,1⟩, ⟨2,3,4,4,3⟩, ⟨2,3,4,4,5⟩, ⟨2,6,4,3,1⟩, ⟨4,0,0,2,0⟩, ⟨4,0,1,3,0⟩, ⟨4,0,1,3,2⟩, ⟨4,0,2,4,0⟩, ⟨4,0,2,4,2⟩, ⟨4,0,2,4,4⟩, ⟨4,3,2,3,0⟩, ⟨4,3,3,4,0⟩, ⟨4,3,3,4,2⟩, ⟨4,6,4,4,0⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
private theorem rows46_eq : rows 4 6 4 = rows46 := by rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
private theorem check46 : coversOutput (negLists rows46 4 6 4) table46 = true := by rfl

theorem negative_cases_4_6 (L : List Cell) (hval : ∀ a ∈ L, Valid 4 6 a)
    (hr : total Cell.r L=4) (hv : total Cell.v L=6)
    (hp : total Cell.p L=4) (hq : total Cell.q L=4)
    (hn : ∃ a ∈ L, Negative a) :
    ∃ K ∈ table46, L.Perm K :=
  coversOutput_sound (by rw [rows46_eq]; exact check46) L hval hr hv hp hq hn

end CurvedJ3.CellLedger
