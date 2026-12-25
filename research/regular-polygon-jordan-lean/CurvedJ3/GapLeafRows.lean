import CurvedJ3.GapMasks
import Mathlib.Data.List.Nodup

namespace CurvedJ3.GapLeafRows
open AuditGap GapMachine GapGeometry GapMasks

@[local simp] private theorem lidpure {α : Type} (x : α) : (pure x : Id α)=x := rfl
@[local simp] private theorem lidbind {α β : Type} (x : Id α) (f : α → Id β) :
    (x >>= f)=f x := rfl

def goodBack (L : Layout) (rs : Array Nat) (u v : Nat) := decide (L.m<v) && atN rs v == mask u

def neighbors (L : Layout) (rs : Array Nat) (u : Nat) :=
  (List.range' 1 L.k).filter (hits (atN rs u))

private theorem hits_iff (a v : Nat) : hits a v=true ↔ a.testBit v=true := by
  by_cases h : a.testBit v=true
  · simp only [hits,bne_iff_ne,h,iff_true]; intro hh
    have z := congrArg (fun n : Nat => n.testBit v) hh
    simpa [Nat.testBit_and,mask_bit,h] using z
  · have z : a &&& mask v = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      by_cases e : j=v
      · subst j; simp [Nat.testBit_and,mask_bit,h]
      · simp [Nat.testBit_and,mask_bit,Ne.symm e]
    simp [hits,h,z]

private theorem scan_list (L : Layout) (rs : Array Nat) (u : Nat) (xs : List Nat) (s : Nat×Bool) :
    forIn (m:=Id) xs s (scanBack L rs u) =
      (s.1 + (xs.filter (hits (atN rs u))).length,
        s.2 && (xs.filter (hits (atN rs u))).all (goodBack L rs u)) := by
  induction xs generalizing s with
  | nil => simp
  | cons v vs ih =>
    rw [List.forIn_cons]
    by_cases hh : hits (atN rs u) v=true
    · by_cases hv : v≤L.m ∨ atN rs v≠mask u
      · have hb : (decide (v≤L.m) || atN rs v != mask u)=true := by simpa using hv
        have hz : goodBack L rs u v=false := by rcases hv with h|h <;> simp [goodBack,h,Nat.not_lt_of_ge] <;> omega
        simp [scanBack,hh,hb,hz,ih,List.filter_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      · have hv' : L.m<v ∧ atN rs v=mask u := by grind
        have hb : (decide (v≤L.m) || atN rs v != mask u)=false := by simp [hv'.2,Nat.not_le_of_lt hv'.1]
        have hz : goodBack L rs u v=true := by simp [goodBack,hv'.1,hv'.2]
        simp [scanBack,hh,hb,hz,ih,List.filter_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · simp [scanBack,hh,ih,List.filter_cons]

private theorem scan_all (L : Layout) (rs : Array Nat) (u : Nat) :
    forIn (m:=Id) [1:L.k+1] (0,true) (scanBack L rs u) =
      ((neighbors L rs u).length,(neighbors L rs u).all (goodBack L rs u)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range',scan_list]; simp [neighbors,Std.Legacy.Range.size]

structure Lengths (L : Layout) (ps : List (Nat×Nat)) where
  len : Nat → ℝ
  A : ℝ
  B : ℝ
  neOne : A ≠ B
  neTwo : A ≠ B+B
  paired : ∀ i j, (i,j)∈ps → len i=len j
  source : ∀ u, 1≤u → u≤L.m → sideMass (row L) len u ps=A
  target : ∀ v, L.m<v → (∃ t,meets (row L) ps v t) → sideMass (row L) len v ps=B

private theorem meets_range {L : Layout} {ps : List (Nat×Nat)} (V : ∀ p∈ps,ValidPair L p)
    {u z} (h : meets (row L) ps u z) : 1≤z ∧ z≤L.k := by
  obtain ⟨i,j,hm,hh⟩ := h
  have v := V _ hm
  rcases hh with ⟨_,h⟩|⟨h,_⟩
  · exact h ▸ ⟨v.rb₀,v.rb⟩
  · exact h ▸ ⟨v.ra₀,v.ra⟩

private theorem mem_neighbors {L : Layout} {ps : List (Nat×Nat)} {s : State} (V : ∀ p∈ps,ValidPair L p)
    (C : Correct L ps s) (u v : Nat) : v∈neighbors L s.2.2 u ↔ meets (row L) ps u v := by
  simp only [neighbors,List.mem_filter,hits_iff]
  constructor
  · exact fun h => (C.rows _ _).1 h.2
  · intro h
    refine ⟨?_,(C.rows _ _).2 h⟩
    have ⟨h₁,h₂⟩ := meets_range V h
    apply List.mem_range'.2; refine ⟨v-1,by omega,?_⟩; omega

private theorem some_neighbor {L : Layout} {ps : List (Nat×Nat)} {s : State} (V : ∀ p∈ps,ValidPair L p)
    (C : Correct L ps s) (u : Nat) (h : atN s.2.2 u ≠ 0) : neighbors L s.2.2 u≠[] := by
  intro h₀; apply h
  apply Nat.eq_of_testBit_eq; intro z
  by_contra! q
  have bit' : (atN s.2.2 u).testBit z=true := by simpa using q
  have hm := (mem_neighbors V C u z).2 ((C.rows _ _).1 bit')
  simp [h₀] at hm

/-- The row scan cannot fire if the return bands have equal ends, every
occupied target row is a full side of length B, and A is neither B nor 2B.
Padded rows of the finite layout are not assumed to have a positive mass. -/
theorem rows_pass {L : Layout} {ps : List (Nat×Nat)} {s : State} (V : ∀ p∈ps,ValidPair L p)
    (C : Correct L ps s) (H : Lengths L ps) (u : Nat) (hu : 1≤u) (hum : u≤L.m) :
    rowBody L s.2.2 u (none,())=pass := by
  by_cases hz : atN s.2.2 u=0
  · simp [rowBody,hz,pass]
  · unfold rowBody
    simp only [bne_iff_ne,hz,not_false_eq_true,if_true]
    rw [scan_all]
    let N := neighbors L s.2.2 u
    have forb : ¬(N.all (goodBack L s.2.2 u)=true ∧ N.length≤2) := by
      rintro ⟨ha,hl⟩
      have nz : N≠[] := some_neighbor V C u hz
      have hSource := H.source u hu hum
      have exactN (z : Nat) : z∈N ↔ meets (row L) ps u z := mem_neighbors V C _ _
      have good (v : Nat) (h : v∈N) : L.m<v ∧ atN s.2.2 v=mask u := by
        simpa [goodBack] using (List.all_eq_true.mp ha v h)
      have hd : N.Nodup := List.Nodup.filter _ (List.nodup_range' 1 (by decide))
      have back (v : Nat) (h : v∈N) (w : Nat) (hm : meets (row L) ps v w) : w=u := by
        have hh := (C.rows _ _).2 hm
        change (atN s.2.2 v).testBit w=true at hh
        simpa [(good _ h).2,mask_bit,eq_comm] using hh
      have target (v : Nat) (h : v∈N) := H.target v (good _ h).1 ⟨u,meets_symm ((exactN _).1 h)⟩
      rcases N with _|⟨v,vs⟩
      · exact nz rfl
      · rcases vs with _|⟨w,ws⟩
        · exact cannot_close_one H.neOne hSource (target v (by simp)) H.paired
            (fun x hx => by simpa using (exactN x).2 hx) (back v (by simp))
        · rcases ws with _|⟨t,ts⟩
          · have hne : v≠w := by simpa using hd
            exact cannot_close_two hne H.neTwo hSource (target v (by simp)) (target w (by simp)) H.paired
              (fun x hx => by simpa using (exactN x).2 hx) (fun z h => back z (by simpa using h))
          · simp at hl
    have flag : (N.all (goodBack L s.2.2 u) && decide (N.length≤2))=false := by
      cases h : N.all (goodBack L s.2.2 u) <;> simp_all
    rw [if_pos hz]
    change (if (N.all (goodBack L s.2.2 u) && decide (N.length ≤ 2)) then fail else pass) = pass
    rw [flag]; rfl
end CurvedJ3.GapLeafRows
