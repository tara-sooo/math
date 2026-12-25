import CurvedJ3.GapGeometry
import audit.GapBridge
import Mathlib.Tactic.Linarith

/-! True unsplit triangle edges are recognized by length alone. This proves
both the triangle-only `longTest` and the mate invariant needed for its key bit.
Input: the three nonempty lists of successive intervals on the complete source
sides, strictly positive lengths summing to A on each, and target intervals
strictly shorter than A; these conditions contain no parity or search guard. -/
namespace CurvedJ3.GapLong
open AuditGap AuditPort

structure Block (len : Nat→ℝ) (A : ℝ) (xs : List Nat) : Prop where
  nonempty : xs≠[]
  pos : ∀ i∈xs, 0<len i
  sum : (xs.map len).sum=A

private theorem mass_nonneg {f : Nat→ℝ} (xs : List Nat) (h : ∀ i∈xs,0<f i) : 0≤(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons,List.sum_cons]; exact add_nonneg (h _ (by simp)).le (ih (fun j hj => h _ (by simp [hj])))

private theorem zero_iff_nil {f : Nat→ℝ} (xs : List Nat) (h : ∀ i∈xs,0<f i) : (xs.map f).sum=0 ↔ xs=[] := by
  cases xs with
  | nil => simp
  | cons i xs =>
    have z:=mass_nonneg (f:=f) xs (fun j hj => h j (by simp [hj]))
    have p:=h i (by simp)
    simp only [List.map_cons,List.sum_cons,List.cons_ne_nil,iff_false]
    linarith

theorem Block.long_iff {len : Nat→ℝ} {A : ℝ} {xs : List Nat} (B : Block len A xs)
    {i : Nat} (hi : i∈xs) : len i=A ↔ xs.length=1 := by
  obtain ⟨s,t,e⟩ := List.append_of_mem hi
  subst xs
  have hs : ∀ j∈s,0<len j := fun j hj => B.pos j (by simp [hj])
  have ht : ∀ j∈t,0<len j := fun j hj => B.pos j (by simp [hj])
  have hs₀:=mass_nonneg s hs; have ht₀:=mass_nonneg t ht
  have total:=B.sum
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at total
  constructor
  · intro eq
    have sz : s=[] := (zero_iff_nil s hs).1 (by linarith)
    have tz : t=[] := (zero_iff_nil t ht).1 (by linarith)
    simp [sz,tz]
  · intro hz
    have sz : s=[] := List.length_eq_zero_iff.mp (by simp only [List.length_append,List.length_cons] at hz; omega)
    have tz : t=[] := List.length_eq_zero_iff.mp (by simp only [List.length_append,List.length_cons] at hz; omega)
    simpa [sz,tz] using total

private noncomputable def full (len : Nat→ℝ) (A : ℝ) (i : Nat) : Bool := decide (len i=A)

private theorem block_count {len A xs} (B : Block len A xs) :
    xs.countP (full len A)=(if xs.length=1 then 1 else 0) := by
  by_cases eq : xs.length=1
  · rw [if_pos eq,←eq]; exact List.countP_eq_length.2 (fun i hi => by simp [full,(B.long_iff hi).2 eq])
  · rw [if_neg eq]; exact List.countP_eq_zero.2 (fun i hi => by simpa [full] using mt (B.long_iff hi).1 eq)

private theorem matching_stats {src full : Nat→Bool} (ps : List (Nat×Nat))
    (same : ∀ p∈ps,full p.1=full p.2)
    (ont : ∀ i∈pairEnds ps,full i=true → src i=true) :
    (pairEnds ps).countP full %2=0 ∧
    ps.countP (fun p => src p.1 != src p.2) + (pairEnds ps).countP full ≤ (pairEnds ps).countP src := by
  induction ps with
  | nil => simp [pairEnds]
  | cons p ps ih =>
    have inP (u) (h : u∈pairEnds ps) : u∈pairEnds (p::ps) := by simpa [pairEnds] using (Or.inr (Or.inr h) : u=p.1 ∨ u=p.2 ∨ u∈pairEnds ps)
    obtain ⟨he,hb⟩ := ih (fun q hq => same _ (by simp [hq])) (fun i hi => ont _ (inP _ hi))
    have eq:=same p (by simp)
    have a:=ont p.1 (by simp [pairEnds]); have b:=ont p.2 (by simp [pairEnds])
    change ((p.1::p.2::pairEnds ps).countP full)%2=0 ∧ _
    change _ ∧ (p::ps).countP (fun p => src p.1 != src p.2)+(p.1::p.2::pairEnds ps).countP full≤(p.1::p.2::pairEnds ps).countP src
    cases f : full p.1 <;> cases l : src p.1 <;> cases r : src p.2 <;>
      simp [List.countP_cons,f,l,r,←eq] at * <;> omega

/-- Stronger than the audit accepts: the unsplit-side count is even, and
all cross-cap bands together fit in the short source intervals. -/
theorem physical_long_test {len : Nat→ℝ} {A : ℝ} (a b c t : List Nat)
    (Ba : Block len A a) (Bb : Block len A b) (Bc : Block len A c)
    (src : Nat→Bool) (ps : List (Nat×Nat)) (cover : (pairEnds ps).Perm (a++b++c++t))
    (hs : ∀ i∈a++b++c, src i=true) (ht : ∀ i∈t,src i=false ∧ len i<A)
    (eqLen : ∀ p∈ps,len p.1=len p.2)
    {ys : List Occupancy} (hsz : source ys = a.length+b.length+c.length) :
    longTest ys (ps.countP (fun p => src p.1 != src p.2))=true := by
  let F := full len A
  have same : ∀ p∈ps,F p.1=F p.2 := fun p h => by simp [F,full,eqLen p h]
  have on : ∀ i∈pairEnds ps,F i=true → src i=true := by
    intro i hi hf
    rcases List.mem_append.mp (cover.mem_iff.mp hi) with ls|lt
    · exact hs i ls
    · exact ((ne_of_lt (ht i lt).2) (by simpa [F,full] using hf)).elim
  obtain ⟨even,bound⟩ := matching_stats ps same on
  have t0 : t.countP F=0 := List.countP_eq_zero.2 (fun i hi => by simpa [F,full] using ne_of_lt (ht _ hi).2)
  have t0' : t.countP src=0 := List.countP_eq_zero.2 (fun i hi => by simp [(ht _ hi).1])
  have sf : (a++b++c).countP src=(a++b++c).length := List.countP_eq_length.2 hs
  have za : a.countP F=(if a.length=1 then 1 else 0) := block_count Ba
  have zb : b.countP F=(if b.length=1 then 1 else 0) := block_count Bb
  have zc : c.countP F=(if c.length=1 then 1 else 0) := block_count Bc
  have z := cover.countP_eq F
  simp only [List.countP_append,za,zb,zc,t0,Nat.add_zero] at z
  rw [z] at even bound
  have w:=cover.countP_eq src
  rw [List.countP_append,sf,t0',Nat.add_zero] at w
  simp only [List.length_append] at w
  have pa : 0<a.length := List.length_pos_iff_ne_nil.2 Ba.nonempty
  have pb : 0<b.length := List.length_pos_iff_ne_nil.2 Bb.nonempty
  have pc : 0<c.length := List.length_pos_iff_ne_nil.2 Bc.nonempty
  simp only [longTest,Bool.and_eq_true_iff,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
  split_ifs at even bound <;> omega

/-- The extra key bit for an interval is its being the sole interval on an
original source side. Matching preserves it even when the two eligible source
sides happen to meet at a tip. For genuine target intervals it is always false. -/
theorem mate_long_bit {len : Nat→ℝ} {A : ℝ} {p : Nat×Nat} (same : len p.1=len p.2)
    (mark : Nat→Bool) (flag : ∀ j, j=p.1 ∨ j=p.2 → (mark j=true ↔ len j=A)) :
    mark p.1=mark p.2 := by
  have a:=flag _ (Or.inl rfl); have b:=flag _ (Or.inr rfl)
  cases e : mark p.1 <;> cases f : mark p.2 <;> simp_all

/-- A computable flag on an actual interval ID: it constitutes a whole one
of the three original triangle edges. Its value is independent of the choice
of cyclic initial point/direction. -/
def onWholeSide (a b c : List Nat) (i : Nat) := decide (a=[i] ∨ b=[i] ∨ c=[i])

theorem whole_flag_iff_len {len : Nat→ℝ} {A : ℝ} {a b c t : List Nat}
    (Ba : Block len A a) (Bb : Block len A b) (Bc : Block len A c)
    (ht : ∀ i∈t,len i<A) {j : Nat} (hj : j∈a++b++c++t) :
    onWholeSide a b c j=true ↔ len j=A := by
  have whole {xs : List Nat} (B : Block len A xs) (e : xs=[j]) : len j=A := by simpa [e] using B.sum
  have single {xs : List Nat} (B : Block len A xs) (hm : j∈xs) (e : len j=A) : xs=[j] := by
    obtain ⟨y,ry⟩ := List.length_eq_one_iff.mp ((B.long_iff hm).1 e)
    have hxy : j=y := by simpa [ry] using hm
    simpa [hxy] using ry
  simp only [onWholeSide,decide_eq_true_eq]
  constructor
  · rintro (e|e|e); exacts [whole Ba e,whole Bb e,whole Bc e]
  · intro e
    simp only [List.mem_append] at hj
    rcases hj with ((ha|hb)|hc)|hz
    · exact Or.inl (single Ba ha e)
    · exact Or.inr (Or.inl (single Bb hb e))
    · exact Or.inr (Or.inr (single Bc hc e))
    · exact ((ne_of_lt (ht _ hz)) e).elim

theorem physical_mate_long_bit {len : Nat→ℝ} {A : ℝ} {a b c t : List Nat}
    (Ba : Block len A a) (Bb : Block len A b) (Bc : Block len A c)
    (ht : ∀ i∈t,len i<A) {ps : List (Nat×Nat)} (cover : (pairEnds ps).Perm (a++b++c++t))
    (matchLength : ∀ p∈ps,len p.1=len p.2) (p : Nat×Nat) (hp : p∈ps) :
    onWholeSide a b c p.1=onWholeSide a b c p.2 := by
  apply mate_long_bit (matchLength p hp)
  intro j e
  apply whole_flag_iff_len (t:=t) Ba Bb Bc ht
  apply cover.mem_iff.1
  apply List.mem_flatMap.mpr
  exact ⟨p,hp, by rcases e with e|e <;> simp [e]⟩

end CurvedJ3.GapLong
