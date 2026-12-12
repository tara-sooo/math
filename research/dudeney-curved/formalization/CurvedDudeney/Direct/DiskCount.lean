import Init

/-!
A finite arithmetic reduction for the three-piece problem. No curve-turn
identity or through-state score occurs in the assumptions. The geometric
content of Local and Counts still has to be supplied by a dissection.
-/
set_option autoImplicit false
namespace CurvedDudeney.Direct.DiskCount

/-- One complementary component. rank is 1 minus its Euler characteristic.
    t,s count polygon tips, split counts split square tips, ft,fs count flats.
    b counts branches and k counts added exterior cuts in this component. -/
structure Row where
  rank : Nat
  t : Nat
  s : Nat
  split : Nat
  ft : Nat
  fs : Nat
  b : Nat
  k : Nat

open Row

/-- The angle congruence is needed only for a disk. -/
structure Local (p : Row) : Prop where
  split_le : p.split ≤ p.s
  cuts_le : p.k ≤ p.b
  euler : p.b + p.split + 2 = p.t + p.s + p.k + 2*p.rank
  angle : p.rank = 0 →
    (2*(p.t : Int) - 3*(p.s : Int) + 6*((p.ft : Int) - (p.fs : Int))) % 12 = 0

def td (p : Row) := if p.rank = 0 ∧ 0 < p.t then 1 else 0
def sd (p : Row) := if p.rank = 0 ∧ p.t = 0 then 1 else 0
def loss (p : Row) := p.rank - 1
def total (xs : List Row) (f : Row → Nat) := (xs.map f).sum

/-- Color a disk by whether it contains a triangle tip. A disk of the
    second kind must pay for two unsplit square tips. -/
theorem diskCost (p : Row) (h : Local p) :
    3 * td p ≤ p.t ∧ 2 * sd p + p.split ≤ p.s := by
  have hs := h.split_le
  have he := h.euler
  have hk := h.cuts_le
  by_cases hr : p.rank = 0
  · have ha := h.angle hr
    by_cases ht : p.t = 0
    · simp only [td, sd, hr, ht, Nat.lt_irrefl, and_false, and_self, if_false, if_true]
      omega
    · have ht' : 0 < p.t := by omega
      simp [td, sd, hr, ht, ht']
      omega
  · simp [td, sd, hr, hs]

theorem diskParity (p : Row) (h : Local p) (hr : p.rank = 0) :
    p.s % 2 = 0 ∧
    (p.t=0 → p.s=2 → (p.ft+p.fs)%2=1) ∧
    (p.t=3 → p.s=0 → (p.ft+p.fs)%2=1) := by
  have := h.angle hr
  omega

private theorem rankBalance (p : Row) : p.rank + td p + sd p = 1 + loss p := by
  unfold td sd loss
  split <;> split <;> omega

structure Sums (xs : List Row) : Prop where
  cuts : total xs k ≤ total xs b
  tc : 3 * total xs td ≤ total xs t
  sc : 2 * total xs sd + total xs split ≤ total xs s
  balance : total xs b + total xs split + 2*(total xs td+total xs sd) =
      total xs t + total xs s + total xs k + 2*total xs loss

theorem sumBounds (xs : List Row) (loc : ∀ p ∈ xs, Local p) : Sums xs := by
  induction xs with
  | nil => constructor <;> simp [total]
  | cons p xs ih =>
    have h := loc p (by simp)
    obtain ⟨a,d,e,f⟩ := ih (fun q hq => loc q (List.mem_cons_of_mem _ hq))
    have hp := h.euler
    have hk := h.cuts_le
    have hr := rankBalance p
    obtain ⟨u,v⟩ := diskCost p h
    have add (g : Row → Nat) : total (p::xs) g = g p + total xs g := by simp [total]
    constructor <;> simp only [add] <;> omega

/-- Component data and original junction counts, before exterior returns. -/
structure Profile (xs : List Row) (jT jS : Nat) : Prop where
  localRows : ∀ p ∈ xs, Local p
  triangle : total xs t = 3
  square : total xs s = 4
  splitLimit : total xs split ≤ 2
  source : 3 ≤ jT
  target : 2 ≤ jS
  opposite : jS = 2 → total xs split = 0
  branches : jT + jS + total xs b = 8

/-- LT and LS count the refined intervals in the two placements. -/
structure Counts (xs : List Row) (m jT jS LT LS : Nat) : Prop extends Profile xs jT jS where
  sourceIntervals : 3 + jT ≤ LT
  targetIntervals : 4 + jS ≤ LS + total xs split
  intervals : LT + LS + total xs split = 7 + jT + jS + total xs k
  pairing : 2*m = LT + LS

/-- The third alternative isolates exactly what still needs geometry. -/
theorem alternatives {xs : List Row} {m jT jS LT LS : Nat}
    (h : Counts xs m jT jS LT LS) :
    (6 ≤ LT ∧ LT ≤ 8 ∧ 5 ≤ LS ∧ total xs k ≤ 2) ∧
    ((m=6 ∧ total xs td=1 ∧ total xs sd=1 ∧ total xs loss=0) ∨
     (m=7 ∧ total xs td=1 ∧ total xs sd=2 ∧ total xs loss=0 ∧ total xs split=0) ∨
     (m=6 ∧ total xs sd=2 ∧ total xs split=0 ∧ total xs k=0 ∧
      total xs b=3 ∧ jT=3 ∧ jS=2 ∧ LT=6 ∧ LS=6)) := by
  obtain ⟨hk,ht,hs,he⟩ := sumBounds xs h.localRows
  obtain ⟨⟨_,a,c,d,e,f,g,i⟩,j,l,o,q⟩ := h
  have eq : total xs td + total xs sd + 4 = m + total xs loss := by omega
  have sizes : m=6 ∨ m=7 := by omega
  have bounds : 6 ≤ LT ∧ LT ≤ 8 ∧ 5 ≤ LS ∧ total xs k ≤ 2 := by omega
  refine ⟨bounds,?_⟩
  rcases sizes with rfl | rfl
  · by_cases sd2 : total xs sd=2
    · exact .inr (.inr (by omega))
    · exact .inl (by omega)
  · exact .inr (.inl (by omega))

/-- At a tight global lower bound every row attains its local bound. -/
private theorem saturated {xs : List Row} {f g : Row → Nat}
    (le : ∀ p ∈ xs, f p ≤ g p) (he : total xs f = total xs g) :
    ∀ p ∈ xs, f p = g p := by
  have mono : ∀ ys : List Row, (∀ p ∈ ys, f p ≤ g p) → total ys f ≤ total ys g := by
    intro ys h
    induction ys with
    | nil => simp [total]
    | cons p ys ih =>
      have hp := h p (by simp)
      have hi := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      simp only [total,List.map_cons,List.sum_cons] at *
      omega
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have head := le a (by simp)
    have rest := fun q (hq : q ∈ xs) => le q (List.mem_cons_of_mem _ hq)
    have tail := mono xs rest
    have add (g : Row → Nat) : total (a::xs) g = g a + total xs g := by simp [total]
    rw [add,add] at he
    intro p hp
    rcases List.mem_cons.mp hp with h | h
    · subst p
      omega
    · exact ih rest (by omega) p h

private theorem totalScale (xs : List Row) (a : Nat) (f : Row → Nat) :
    total xs (fun p => a*f p) = a*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons p xs ih =>
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *
    rw [ih]

theorem zeroTotal {xs : List Row} {f : Row → Nat} (h : total xs f = 0) :
    ∀ p ∈ xs, f p = 0 := by
  have zero : total xs (fun _ => 0) = 0 := by
    clear h
    induction xs with
    | nil => rfl
    | cons p xs ih => simpa [total] using ih
  intro p hp
  exact (saturated (f := fun _ => 0) (g := f) (fun _ _ => Nat.zero_le _) (zero.trans h.symm) p hp).symm

/-- In either ordinary regime, every component has rank at most one and
    all three triangle tips lie in the unique disk counted by td. -/
theorem normalRows {xs : List Row} {m jT jS LT LS : Nat}
    (h : Counts xs m jT jS LT LS)
    (ht : total xs td = 1) (hl : total xs loss = 0) :
    ∀ p ∈ xs, p.rank ≤ 1 ∧ p.t = 3 * td p := by
  intro p hp
  have h0 := zeroTotal hl p hp
  unfold loss at h0
  refine ⟨by omega, ?_⟩
  symm
  apply saturated (f := fun p => 3 * td p) (g := t)
    (fun q hq => (diskCost q (h.localRows q hq)).1) _ p hp
  rw [totalScale, ht,h.triangle]

/-- The two S disks account for all four S tips, including in the one
    unresolved six-pair case. -/
theorem twoSquareDisks {xs : List Row} {m jT jS LT LS : Nat}
    (h : Counts xs m jT jS LT LS) (hs : total xs sd = 2) :
    ∀ p ∈ xs, p.split = 0 ∧ p.s = 2 * sd p := by
  have sp : total xs split = 0 := by
    have := (sumBounds xs h.localRows).sc
    rw [hs,h.square] at this
    omega
  intro p hp
  refine ⟨zeroTotal sp p hp, ?_⟩
  symm
  apply saturated (f := fun p => 2 * sd p) (g := s)
    (fun q hq => Nat.le_trans (Nat.le_add_right _ _) (diskCost q (h.localRows q hq)).2) _ p hp
  rw [totalScale, hs, h.square]

/-- The remaining case has two branch-free square-tip disks. In particular
    the two triangle sides used later for the normal-crossing argument still
    have to be constructed geometrically. -/
theorem exceptionalRows {xs : List Row} {jT jS LT LS : Nat}
    (h : Counts xs 6 jT jS LT LS) (hs : total xs sd = 2) :
    ∀ p ∈ xs, 0 < p.s → p.rank=0 ∧ p.t=0 ∧ p.s=2 ∧ p.split=0 ∧ p.b=0 ∧ p.k=0 := by
  have k0 : total xs k=0 := by
    rcases (alternatives h).2 with h6|h7|ex
    · omega
    · omega
    · exact ex.2.2.2.1
  intro p hp pos
  have hk := zeroTotal k0 p hp
  have he := (h.localRows p hp).euler
  obtain ⟨hz,hsq⟩ := twoSquareDisks h hs p hp
  unfold sd at hsq
  split at hsq <;> omega

end CurvedDudeney.Direct.DiskCount
