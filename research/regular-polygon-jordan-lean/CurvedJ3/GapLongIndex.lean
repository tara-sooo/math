import CurvedJ3.GapLong
import audit.GapFast

/-! Identify the *executable* strong key's extra bit with the actual
whole-side flag. A numbered triangle cap begins at a true tip; after s,t,u
strictly positive numbers of intervals its next true tips are s, s+t, and 0.
No assumption on the number of flats or their colours is made. -/
namespace CurvedJ3.GapLongIndex
open AuditGap GapLong

def next (l i : Nat) := if i+1=l then 0 else i+1

def digit (a : List Nat) (i : Nat) := a[i]?.getD 0
def tip (a : List Nat) (i : Nat) := digit a i%2==1

private theorem next_lt {l i : Nat} (hi:i<l) : next l i<l := by
  unfold next; split_ifs <;> omega

private theorem range_single {s n i : Nat} : List.range' s n = [i] ↔ n=1 ∧ i=s := by
  constructor
  · intro h
    have hn := congrArg List.length h
    have nn : n=1 := by simpa using hn
    subst n
    exact ⟨rfl,by simpa [List.range'_succ,eq_comm] using h⟩
  · rintro ⟨rfl,rfl⟩; simp [List.range'_succ]

private theorem consecutive {s t u i : Nat} (a : 0<s) (b : 0<t) (c : 0<u)
    (hi:i<s+t+u) :
    ((i=0 ∨ i=s ∨ i=s+t) ∧ (next (s+t+u) i=0 ∨ next (s+t+u) i=s ∨ next (s+t+u) i=s+t)) ↔
    ((s=1 ∧ i=0) ∨ (t=1 ∧ i=s) ∨ (u=1 ∧ i=s+t)) := by
  constructor
  · rintro ⟨p,q⟩
    rcases p with h|h|h
    · refine Or.inl ⟨?_,h⟩
      unfold next at q; split_ifs at q <;> rcases q with q|q|q <;> try omega
      all_goals exact False.elim q
    · refine Or.inr (Or.inl ⟨?_,h⟩)
      unfold next at q; split_ifs at q <;> rcases q with q|q|q <;> try omega
      all_goals exact False.elim q
    · refine Or.inr (Or.inr ⟨?_,h⟩)
      unfold next at q; split_ifs at q <;> rcases q with q|q|q <;> try omega
      all_goals exact False.elim q
  · rintro (⟨hs,hi⟩|⟨ht,hi⟩|⟨hu,hi⟩)
    · refine ⟨Or.inl hi,Or.inr (Or.inl ?_)⟩; unfold next; split_ifs <;> omega
    · refine ⟨Or.inr (Or.inl hi),Or.inr (Or.inr ?_)⟩; unfold next; split_ifs <;> omega
    · refine ⟨Or.inr (Or.inr hi),Or.inl ?_⟩; unfold next; split_ifs <;> omega

structure TipOrder (a : List Nat) (s t u : Nat) : Prop where
  hs : 0<s
  ht : 0<t
  hu : 0<u
  len : a.length=s+t+u
  positions : ∀ i, i<a.length → (tip a i=true ↔ i=0 ∨ i=s ∨ i=s+t)

/-- Complete equivalence, including indexed target intervals (i >= a.length),
not just preservation of the bit along the actual source. -/
theorem flag_eq_whole {a : List Nat} {s t u : Nat} (H : TipOrder a s t u) (i : Nat) :
    (decide (i<a.length) && tip a i && tip a (next a.length i))=
      onWholeSide (List.range' 0 s) (List.range' s t) (List.range' (s+t) u) i := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,onWholeSide,range_single]
  by_cases hi : i<a.length
  · rw [H.positions i hi,H.positions _ (next_lt hi)]
    simp only [hi,true_and]
    rw [H.len]
    exact consecutive H.hs H.ht H.hu (H.len ▸ hi)
  · have := H.len; have := H.hs; have := H.ht; have := H.hu; omega

/-- Individual cap key: this is extracted from the checker's own cyclic zip,
not a premise that the strong key has the expected meaning. -/
theorem capKey_at (src : Bool) {a : List Nat} {i : Nat} (hi : i<a.length) :
    (capKeys src a)[i]?.getD 0=intervalKey src (digit a i) (digit a (next a.length i)) := by
  cases a with
  | nil => simp at hi
  | cons x xs =>
    have ha : i<(x::xs).length := hi
    have val : (x::xs)[i]? = some ((x::xs)[i]) := List.getElem?_eq_some_iff.mpr ⟨ha,rfl⟩
    by_cases last : i=xs.length
    · have hn : next (x::xs).length i=0 := by simp [next,last]
      rw [hn]
      simp only [capKeys,List.getElem?_zipWith,digit,val]
      have hz : (xs++[x])[i]?=some x := by simp [last,List.getElem?_append_right]
      simp [hz]
    · have hle : i<xs.length := by simp at hi; omega
      have hn : next (x::xs).length i=i+1 := by simp [next,last]
      rw [hn]
      simp [capKeys,List.getElem?_zipWith,digit,List.getElem?_append_left hle,val,hle]

structure Entry where
  src : Bool
  a : Nat
  b : Nat

def entry (a b : List Nat) (i : Nat) : Entry :=
  if i<a.length then ⟨true,digit a i,digit a (next a.length i)⟩
  else ⟨false,digit b (i-a.length),digit b (next b.length (i-a.length))⟩

def Entry.flag (e : Entry) := e.src && e.a%2==1 && e.b%2==1

def SameColors (e f : Entry) := (e.a/2=f.a/2 ∧ e.b/2=f.b/2) ∨ (e.a/2=f.b/2 ∧ e.b/2=f.a/2)

theorem entry_flag {a b : List Nat} {s t u : Nat} (H : TipOrder a s t u) (i : Nat) :
    (entry a b i).flag = onWholeSide (List.range' 0 s) (List.range' s t) (List.range' (s+t) u) i := by
  rw [← flag_eq_whole H]; by_cases hi : i<a.length <;> simp [entry,Entry.flag,hi,tip]

theorem indexed_key {a b : List Nat} {m : Nat} {sh : List AuditPort.Shape} {ys : List AuditPort.Occupancy}
    {i : Nat} (hi : i<a.length+b.length) :
    (strongLayout m sh ys a b).keys[i]?.getD 0 =
    intervalKey (entry a b i).src (entry a b i).a (entry a b i).b := by
  by_cases hs : i<a.length
  · have hs' : i < (capKeys true a).length := by simpa using hs
    simpa [strongLayout,entry,hs,List.getElem?_append_left hs'] using capKey_at true hs
  · have hs' : (capKeys true a).length≤i := by simp; omega
    have it : i-a.length<b.length := by omega
    simpa [strongLayout,entry,hs,List.getElem?_append_right hs'] using capKey_at false it

private theorem key_of_colors {e f : Entry} (hc : SameColors e f) (hf : e.flag=f.flag) :
    intervalKey e.src e.a e.b=intervalKey f.src f.a f.b := by
  change _ at hf
  unfold intervalKey
  change (if e.flag then 32 else 0) + _ + _ = (if f.flag then 32 else 0) + _ + _
  rw [hf]
  rcases hc with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,min_comm,max_comm]

/-- The auditor's strong-key lookup agrees at the two actual matched ends.
The extra bit is proved from physical positive lengths and the numbered true
tips, while the base part is only the actual unordered adjacent colors. -/
theorem strong_matched_key {a b : List Nat} {s t u m : Nat} {sh : List AuditPort.Shape} {ys : List AuditPort.Occupancy}
    (H : TipOrder a s t u) {len : Nat→ℝ} {A : ℝ} {target : List Nat}
    (B₀ : Block len A (List.range' 0 s)) (B₁ : Block len A (List.range' s t))
    (B₂ : Block len A (List.range' (s+t) u)) (ht : ∀ j∈target, len j<A)
    {ps : List (Nat×Nat)} (cover : (pairEnds ps).Perm (List.range' 0 s++List.range' s t++List.range' (s+t) u++target))
    (eqLen : ∀ p∈ps,len p.1=len p.2) {p : Nat×Nat} (hp : p∈ps) (hi:p.1<a.length+b.length) (hj:p.2<a.length+b.length)
    (adj : SameColors (entry a b p.1) (entry a b p.2)) :
    (strongLayout m sh ys a b).keys[p.1]?.getD 0=(strongLayout m sh ys a b).keys[p.2]?.getD 0 := by
  rw [indexed_key hi,indexed_key hj]
  apply key_of_colors adj
  rw [entry_flag H,entry_flag H]
  exact physical_mate_long_bit B₀ B₁ B₂ ht cover eqLen p hp
end CurvedJ3.GapLongIndex
