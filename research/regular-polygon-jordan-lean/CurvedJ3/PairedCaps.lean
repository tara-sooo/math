import CurvedJ3.CyclicPorts
import Mathlib.Logic.Relation

/-!
# From actual paired colored cap intervals to cross-port parity and bounds

An occurrence has a cap tag and the two adjacent gap colors. Each tagged
cycle contributes exactly one occurrence per gap. A band matching consumes
these occurrences, with multiplicity, in unordered pairs; it preserves the
unordered pair of endpoint colors, and it may reverse direction.
-/
namespace CurvedJ3.PairedCaps
open CyclicPorts

structure Occ (α : Type*) where
  cap : Bool
  fst : α
  snd : α

def walk (t : Bool) {α : Type*} (x : α) : List α → α → List (Occ α)
  | [],z => [⟨t,x,z⟩]
  | y::ys,z => ⟨t,x,y⟩::walk t y ys z

def cycle (t : Bool) {α : Type*} : List α → List (Occ α)
  | [] => []
  | x::xs => walk t x xs x

def occurrences {α : Type*} (pairs : List (Occ α × Occ α)) : List (Occ α) :=
  pairs.flatMap (fun p => [p.1,p.2])

def agrees {α : Type*} (u v : Occ α) : Prop :=
  (u.fst=v.fst ∧ u.snd=v.snd) ∨ (u.fst=v.snd ∧ u.snd=v.fst)

def Matches {α : Type*} (S T : List α) (pairs : List (Occ α × Occ α)) : Prop :=
  (occurrences pairs).Perm (cycle true S ++ cycle false T) ∧ ∀ p ∈ pairs, agrees p.1 p.2

private def mass {α : Type*} (f : α→ℕ) (l : List α) := (l.map f).sum
@[simp] private theorem mass_cons {α : Type*} (f : α→ℕ) (x : α) (l : List α) :
    mass f (x::l) = f x + mass f l := rfl
@[simp] private theorem mass_nil {α : Type*} (f : α→ℕ) : mass f [] = 0 := rfl

private theorem mass_append {α : Type*} (f : α→ℕ) (l r : List α) :
    mass f (l++r)=mass f l+mass f r := by simp [mass,List.sum_append_nat]

private def tagCount {α : Type*} (t : Bool) (o : Occ α) : ℕ := if o.cap=t then 1 else 0
private def goodCount {α : Type*} (t : Bool) (f : α→Bool) (o : Occ α) : ℕ :=
  if o.cap=t then inside (f o.fst) (f o.snd) else 0
private def crossCharge {α : Type*} (p : Occ α × Occ α) : ℕ := if p.1.cap=p.2.cap then 0 else 1
def crossNumber {α : Type*} (pairs : List (Occ α × Occ α)) := mass crossCharge pairs

private theorem mass_walk_tag {α : Type*} (s t : Bool) (x z : α) (l : List α) :
    mass (tagCount s) (walk t x l z) = if t=s then l.length+1 else 0 := by
  induction l generalizing x with
  | nil => by_cases h:t=s <;> simp [walk,tagCount,h]
  | cons y ys ih =>
    have hx := ih y
    by_cases h:t=s <;> simp [walk,tagCount,h] at hx ⊢ <;> omega

private theorem mass_cycle_tag {α : Type*} (s t : Bool) (l : List α) :
    mass (tagCount s) (cycle t l) = if t=s then l.length else 0 := by
  cases l with
  | nil => simp [cycle]
  | cons x xs => simp [cycle,mass_walk_tag]

private theorem mass_walk_good {α : Type*} (s t : Bool) (f : α→Bool) (x z : α) (l : List α) :
    mass (goodCount s f) (walk t x l z) =
      if t=s then walkCount inside (f x) (l.map f) (f z) else 0 := by
  induction l generalizing x with
  | nil => by_cases h:t=s <;> simp [walk,goodCount,walkCount,h]
  | cons y ys ih =>
    have hx := ih y
    by_cases h:t=s <;> simp [walk,goodCount,walkCount,h] at hx ⊢ <;> omega

private theorem mass_cycle_good {α : Type*} (s t : Bool) (f : α→Bool) (l : List α) :
    mass (goodCount s f) (cycle t l) = if t=s then tour inside (l.map f) else 0 := by
  cases l with
  | nil => simp [cycle,tour]
  | cons x xs => simp [cycle,tour,mass_walk_good]

private theorem parity_pairs {α : Type*} (s : Bool) (P : List (Occ α × Occ α)) :
    crossNumber P % 2 = mass (tagCount s) (occurrences P) % 2 := by
  induction P with
  | nil => rfl
  | cons uv tail ih =>
    rcases uv with ⟨⟨uc,u,v⟩,⟨vc,x,y⟩⟩
    cases s <;> cases uc <;> cases vc <;>
      simp [crossNumber,occurrences,crossCharge,tagCount] at ih ⊢ <;> omega

private theorem walk_support {α : Type*} (t : Bool) (x z : α) (xs W : List α)
    (hx : x∈W) (hz : z∈W) (hl : ∀ y∈xs, y∈W) :
    ∀ o∈walk t x xs z, o.cap=t ∧ o.fst∈W ∧ o.snd∈W := by
  induction xs generalizing x with
  | nil => simp [walk,hx,hz]
  | cons y ys ih =>
    intro o ho
    rcases List.mem_cons.mp ho with h|h
    · subst o; exact ⟨rfl,hx,hl y (by simp)⟩
    · exact ih y (hl y (by simp)) (fun v hv => hl v (by simp [hv])) o h

private theorem cycle_support {α : Type*} (s : Bool) (l : List α) :
    ∀ o∈cycle s l, o.cap=s ∧ o.fst∈l ∧ o.snd∈l := by
  cases l with
  | nil => simp [cycle]
  | cons x xs => exact walk_support s x x xs _ (by simp) (by simp) (fun y hy => by simp [hy])

private theorem endpoints_on_cap {α : Type*} {S T : List α} {P : List (Occ α × Occ α)}
    (hm : Matches S T P) {o : Occ α} (h : o ∈ occurrences P) :
    o.fst∈(if o.cap then S else T) ∧ o.snd∈(if o.cap then S else T) := by
  rcases List.mem_append.mp (hm.1.mem_iff.mp h) with h|h
  · obtain ⟨hc,hf,hs⟩ := cycle_support true S o h
    simpa [hc] using And.intro hf hs
  · obtain ⟨hc,hf,hs⟩ := cycle_support false T o h
    simpa [hc] using And.intro hf hs

private def both {α : Type*} [DecidableEq α] (S T : List α) (x : α) : Bool :=
  decide (x∈S ∧ x∈T)

/-- A cap gap's color is marked exactly when that complementary component
visits both caps. -/
def marked {α : Type*} [DecidableEq α] (S T : List α) := both S T

private theorem both_ends {α : Type*} [DecidableEq α] {S T : List α} {u v : Occ α}
    (hu : u.fst∈(if u.cap then S else T) ∧ u.snd∈(if u.cap then S else T))
    (hv : v.fst∈(if v.cap then S else T) ∧ v.snd∈(if v.cap then S else T))
    (hb : agrees u v) (hc : u.cap≠v.cap) :
    both S T u.fst=true ∧ both S T u.snd=true ∧ both S T v.fst=true ∧ both S T v.snd=true := by
  cases hU : u.cap <;> cases hV : v.cap <;>
    rcases hb with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp_all [both,hU,hV,h₁,h₂]

private theorem charge_le {α : Type*} [DecidableEq α] {S T : List α} {P : List (Occ α × Occ α)}
    (hm : Matches S T P) (s : Bool) (p : Occ α × Occ α) (hp : p ∈ P) :
    crossCharge p ≤ goodCount s (both S T) p.1 + goodCount s (both S T) p.2 := by
  by_cases h:p.1.cap=p.2.cap
  · simp [crossCharge,h]
  have hu : p.1∈occurrences P := List.mem_flatMap.mpr ⟨p,hp,by simp⟩
  have hv : p.2∈occurrences P := List.mem_flatMap.mpr ⟨p,hp,by simp⟩
  obtain ⟨h1,h2,h3,h4⟩ := both_ends (endpoints_on_cap hm hu) (endpoints_on_cap hm hv) (hm.2 p hp) h
  cases s <;> cases hU:p.1.cap <;> cases hV:p.2.cap <;>
    simp_all [crossCharge,goodCount,inside]

private theorem accumulated {α : Type*} (f : Occ α→ℕ) (P : List (Occ α × Occ α))
    (hp : ∀ z∈P, crossCharge z ≤ f z.1 + f z.2) :
    crossNumber P ≤ mass f (occurrences P) := by
  induction P with
  | nil => exact Nat.le_refl _
  | cons z l ih =>
    have hz := hp z (by simp)
    have h := ih (fun x hx => hp x (by simp [hx]))
    simp only [crossNumber,occurrences,List.flatMap_cons,List.cons_append,List.nil_append,mass_cons] at *
    omega

/-- Four of the six conjuncts of the low-topology port test follow solely
from the matched cyclic rims, without knowing an orientation, any particular
realization in the plane, or the choices of interval lengths. -/
theorem cross_parity_and_bounds {α : Type*} [DecidableEq α] {S T : List α}
    {P : List (Occ α × Occ α)} (hm : Matches S T P) :
    crossNumber P % 2 = S.length % 2 ∧ crossNumber P % 2 = T.length % 2 ∧
    crossNumber P ≤ AuditPort.capBound ((S.map (marked S T)).countP id) S.length ∧
    crossNumber P ≤ AuditPort.capBound ((T.map (marked S T)).countP id) T.length := by
  have mass_reorder (f : Occ α → ℕ) :
      mass f (occurrences P)=mass f (cycle true S)+mass f (cycle false T) :=
    ((hm.1.map f).sum_nat).trans (mass_append f _ _)
  have ps := parity_pairs true P
  have pt := parity_pairs false P
  rw [mass_reorder,mass_cycle_tag,mass_cycle_tag] at ps pt
  have bounds (s : Bool) := accumulated (goodCount s (both S T)) P (charge_le hm s)
  have bs := bounds true
  have bt := bounds false
  rw [mass_reorder,mass_cycle_good,mass_cycle_good] at bs bt
  simp at ps pt bs bt
  exact ⟨ps,pt,Nat.le_trans bs (by simpa [marked] using both_endpoints_bound (S.map (both S T))),
    Nat.le_trans bt (by simpa [marked] using both_endpoints_bound (T.map (both S T)))⟩

/-! A single color on a cap supplies an even number of crossing endpoint
incidences. If there is only one gap of this color on the cap, an interval
cannot have *two* endpoints of that color (the rim has at least two gaps).
Consequently one mixed disk touching a crossing band in this situation
requires two different crossing bands. -/

private def bit {α : Type*} [DecidableEq α] (A x : α) : ℕ := if x=A then 1 else 0
private def hits {α : Type*} [DecidableEq α] (A : α) (o : Occ α) : ℕ :=
  bit A o.fst + bit A o.snd
private def tagHits {α : Type*} [DecidableEq α] (s : Bool) (A : α) (o : Occ α) : ℕ :=
  if o.cap=s then hits A o else 0
private def crossHits {α : Type*} [DecidableEq α] (s : Bool) (A : α)
    (p : Occ α × Occ α) : ℕ :=
  if p.1.cap=p.2.cap then 0 else tagHits s A p.1 + tagHits s A p.2

def crossIncidence {α : Type*} [DecidableEq α] (s : Bool) (A : α)
    (P : List (Occ α × Occ α)) : ℕ := mass (crossHits s A) P

private theorem hits_agree {α : Type*} [DecidableEq α] (A : α) {u v : Occ α}
    (h : agrees u v) : hits A u = hits A v := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [hits,h₁,h₂,Nat.add_comm]

private theorem walk_endpoint_mass {α : Type*} [DecidableEq α] (s t : Bool) (A x z : α) (l : List α) :
    mass (tagHits s A) (walk t x l z) =
      if t=s then bit A x + 2*mass (bit A) l + bit A z else 0 := by
  induction l generalizing x with
  | nil => by_cases h:t=s <;> simp [walk,tagHits,hits,h]
  | cons y ys ih =>
    have hrec := ih y
    by_cases h:t=s <;> simp [walk,tagHits,hits,h] at hrec ⊢ <;> omega

private theorem cycle_endpoint_mass {α : Type*} [DecidableEq α] (s t : Bool) (A : α) (l : List α) :
    mass (tagHits s A) (cycle t l) = if t=s then 2*mass (bit A) l else 0 := by
  cases l with
  | nil => simp [cycle]
  | cons x xs => by_cases h:t=s <;> simp [cycle,walk_endpoint_mass,h] <;> omega

private theorem pair_endpoint_parity {α : Type*} [DecidableEq α] (s : Bool) (A : α)
    (P : List (Occ α × Occ α)) (hc : ∀ p∈P, agrees p.1 p.2) :
    crossIncidence s A P % 2 = mass (tagHits s A) (occurrences P) % 2 := by
  induction P with
  | nil => rfl
  | cons p l ih =>
    have he := hits_agree A (hc p (by simp))
    have hrec := ih (fun p hp => hc p (by simp [hp]))
    unfold crossIncidence at *
    simp only [mass_cons,occurrences,List.flatMap_cons,List.cons_append,List.nil_append] at *
    by_cases h:p.1.cap=p.2.cap
    · by_cases heq:p.2.cap=s <;> simp [crossHits,tagHits,h,he,heq] at * <;> omega
    · simp [crossHits,h] at *; omega

theorem crossing_color_even {α : Type*} [DecidableEq α] {S T : List α}
    {P : List (Occ α × Occ α)} (hm : Matches S T P) (s : Bool) (A : α) :
    crossIncidence s A P % 2 = 0 := by
  have e := pair_endpoint_parity s A P hm.2
  have per := (hm.1.map (tagHits s A)).sum_nat
  change mass _ _ = mass _ _ at per
  rw [per,mass_append,cycle_endpoint_mass,cycle_endpoint_mass] at e
  cases s <;> simp_all

private theorem le_mass {α : Type*} (f : α→ℕ) {x : α} {l : List α} (h : x∈l) :
    f x≤mass f l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [mass_cons]
    rcases List.mem_cons.mp h with h|h
    · subst a; omega
    · have := ih h; omega

/-- Count gaps of a specified color on one rim. -/
def gapCount {α : Type*} [DecidableEq α] (A : α) (l : List α) :=
  (l.map (fun a => decide (a=A))).countP id

private theorem no_double_hit {α : Type*} [DecidableEq α] {s : Bool} {A : α} {l : List α}
    {o : Occ α} (ho : o∈cycle s l) (hone : gapCount A l=1) (hlen : 2≤l.length) :
    hits A o ≤ 1 := by
  let f : α→Bool := fun x => decide (x=A)
  have hc : (l.map f).countP id=1 := hone
  have hbound := both_endpoints_bound (l.map f)
  rw [hc,List.length_map] at hbound
  have hlt : 1<l.length := hlen
  simp [AuditPort.capBound,hlt] at hbound
  have hf := le_mass (goodCount s f) ho
  rw [mass_cycle_good,if_pos rfl] at hf
  have tag := (cycle_support s l o ho).1
  by_cases h1:o.fst=A <;> by_cases h2:o.snd=A <;>
    simp [goodCount,tag,f,inside,h1,h2,hits,bit] at * <;> omega

private theorem crossing_charge_bounded {α : Type*} [DecidableEq α]
    {S T : List α} {P : List (Occ α × Occ α)} (hm : Matches S T P)
    (s : Bool) (A : α) (hone : gapCount A (if s then S else T) = 1)
    (hlen : 2≤(if s then S else T).length) (p : Occ α × Occ α) (hp : p∈P) :
    crossHits s A p ≤ crossCharge p := by
  have hit (o : Occ α) (h : o∈occurrences P) (ht : o.cap=s) : hits A o≤1 := by
    rcases List.mem_append.mp (hm.1.mem_iff.mp h) with h|h
    · have e := (cycle_support true S o h).1
      have hs : s=true := ht.symm.trans e
      rw [hs] at hone hlen
      exact no_double_hit h (by simpa using hone) (by simpa using hlen)
    · have e := (cycle_support false T o h).1
      have hs : s=false := ht.symm.trans e
      rw [hs] at hone hlen
      exact no_double_hit h (by simpa using hone) (by simpa using hlen)
  have h₁ := hit p.1 (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)
  have h₂ := hit p.2 (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)
  cases s <;> cases hU:p.1.cap <;> cases hV:p.2.cap <;>
    simp_all [crossHits,crossCharge,tagHits]

private theorem mass_mono {α : Type*} (f g : α → ℕ) (l : List α)
    (h : ∀ a∈l, f a≤g a) : mass f l≤mass g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have ha := h a (by simp)
    have hh := ih (fun x hx => h x (by simp [hx]))
    simp only [mass_cons]
    omega

/-- One cap has a unique gap of color A. If a crossing band touches this
color, there are at least two crossing pairs in the actual matching. This
requires no cyclic topology of the opposite cap or matched-band orientation. -/
theorem two_bands_at_single_gap {α : Type*} [DecidableEq α] {S T : List α}
    {P : List (Occ α × Occ α)} (hm : Matches S T P) (s : Bool) (A : α)
    (hone : gapCount A (if s then S else T)=1) (hlen : 2≤(if s then S else T).length)
    (hh : 0<crossIncidence s A P) : 2≤crossNumber P := by
  have he := crossing_color_even hm s A
  have hb : crossIncidence s A P≤crossNumber P := mass_mono _ _ P (crossing_charge_bounded hm s A hone hlen)
  omega

/-- Adjacency of a single color after collapsing positions on each cap.
Any physical walk along a boundary of that color projects to a sequence of
these steps, since a band attaches matched colors at its two ends. -/
def ColorStep {α : Type*} [DecidableEq α] (P : List (Occ α × Occ α)) (A : α) (s t : Bool) : Prop :=
  s=t ∨ ∃ p∈P, 0 < hits A p.1 ∧
    ((s=p.1.cap ∧ t=p.2.cap) ∨ (s=p.2.cap ∧ t=p.1.cap))

theorem crossing_incidence_of_connected_color {α : Type*} [DecidableEq α] {S T : List α}
    {P : List (Occ α × Occ α)} (hm : Matches S T P) (A : α) (cap : Bool)
    (hpath : Relation.ReflTransGen (ColorStep P A) true false) :
    0 < crossIncidence cap A P := by
  by_contra hn
  have hzero : crossIncidence cap A P=0 := by omega
  have step {s t : Bool} (h : ColorStep P A s t) : s=t := by
    rcases h with h|⟨p,hp,hfirst,htags⟩
    · exact h
    · have hsnd : 0<hits A p.2 := (hits_agree A (hm.2 p hp)) ▸ hfirst
      have hle : crossHits cap A p ≤ crossIncidence cap A P := le_mass _ hp
      by_contra hne
      rcases htags with ⟨hs,ht⟩|⟨hs,ht⟩ <;>
        cases cap <;> cases hU:p.1.cap <;> cases hV:p.2.cap <;>
        simp_all [crossHits,tagHits] <;> omega
  have consv {s t : Bool} (h : Relation.ReflTransGen (ColorStep P A) s t) : s=t := by
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (step h)
  exact Bool.noConfusion (consv (s:=true) (t:=false) hpath)

theorem two_bands_of_connected_single_gap {α : Type*} [DecidableEq α] {S T : List α}
    {P : List (Occ α × Occ α)} (hm : Matches S T P) (s : Bool) (A : α)
    (hone : gapCount A (if s then S else T)=1) (hlen : 2≤(if s then S else T).length)
    (hpath : Relation.ReflTransGen (ColorStep P A) true false) : 2≤crossNumber P :=
  two_bands_at_single_gap hm s A hone hlen (crossing_incidence_of_connected_color hm A s hpath)

end CurvedJ3.PairedCaps
