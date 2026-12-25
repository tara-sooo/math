import audit.GapBridge
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Find

/-! Reindex an actual circular cap, without prescribing a global orientation; compute
the parity of unordered colors (and the source-full-side bit) separately on
the two caps before testing the small residual list. -/
namespace CurvedJ3.AuditGap
open AuditPort

def tipStart (a : List Nat) : Bool := a.head?.getD 0 % 2 == 1

/-- An integer objective suffices even if symbols were not base-eight digits:
ties may simply keep extra words. -/
def score (a : List Nat) := a.foldl (fun x i => 8*x+i) 0

def readings (a : List Nat) := (List.range (a.length+1)).map a.rotate ++
  (List.range (a.reverse.length+1)).map a.reverse.rotate

def canonical (a : List Nat) : Bool :=
  (readings a).all fun b => !tipStart b || decide (score a ≤ score b)

theorem mem_readings {a b : List Nat} : b ∈ readings a ↔
    a.IsRotated b ∨ a.reverse.IsRotated b := by
  simp only [readings,List.mem_append,List.isRotated_iff_mem_map_range]

theorem readings_trans {a b c : List Nat} (h : b ∈ readings a)
    (k : c ∈ readings b) : c ∈ readings a := by
  rw [mem_readings] at h k ⊢
  rcases h with h|h <;> rcases k with k|k
  · exact Or.inl (h.trans k)
  · exact Or.inr (h.reverse.trans k)
  · exact Or.inr (h.trans k)
  · exact Or.inl (by simpa using h.reverse.trans k)

/-- Every nonempty true-tip reading has a true-tip dihedral representative
satisfying the executable test. This only fixes choices of numbering, not
motions, and returns an actual alternative reading of the *same* cap. -/
theorem choose_reading {a : List Nat} (ht : tipStart a = true) :
    ∃ b ∈ readings a, tipStart b = true ∧ canonical b = true := by
  classical
  let P (x : Nat) := ∃ b ∈ readings a, tipStart b = true ∧ score b=x
  have hp : ∃ x, P x := ⟨score a,a,mem_readings.mpr (Or.inl (List.IsRotated.refl _)),ht,rfl⟩
  obtain ⟨b,hb,tb,eb⟩ := Nat.find_spec hp
  refine ⟨b,hb,tb,List.all_eq_true.mpr ?_⟩
  intro c hc
  by_cases tc : tipStart c = true
  · have hle := Nat.find_min' hp (show P (score c) from ⟨c,readings_trans hb hc,tc,rfl⟩)
    simp [tc,eb,hle]
  · simp [tc]

theorem perm_of_reading {a b : List Nat} (h : b ∈ readings a) : a.Perm b := by
  rcases mem_readings.mp h with h|h
  · exact h.perm
  · exact a.reverse_perm.symm.trans h.perm

/-- A whole long source interval can only be paired to another such
interval. Adding the corresponding private key class is a *necessary*
condition; there is no added metric hypothesis beyond the longer side. -/
def intervalKey (src : Bool) (i j : Nat) : Nat :=
  let u := i / 2; let v := j / 2
  (if src && i%2==1 && j%2==1 then 32 else 0) + min u v * 8 + max u v

def capKeys (src : Bool) : List Nat → List Nat
  | [] => []
  | i::is => (i::is).zipWith (intervalKey src) (is++[i])

@[simp] theorem length_capKeys (src : Bool) (a : List Nat) :
    (capKeys src a).length=a.length := by
  cases a <;> simp [capKeys]

def signature (src : Bool) (a : List Nat) : Nat :=
  (capKeys src a).foldl (fun x i => x ^^^ mask i) 0

def strongLayout (m : Nat) (sh : List Shape) (ys : List Occupancy) (a b : List Nat) : Layout :=
  { layout m sh ys a b with keys := (capKeys true a ++ capKeys false b).toArray }

private theorem fold_xor (xs : List Nat) (n : Nat) :
    xs.foldl (fun x i => x ^^^ mask i) n = n ^^^ xs.foldl (fun x i => x ^^^ mask i) 0 := by
  induction xs generalizing n with
  | nil => simp
  | cons z zs ih =>
    simp only [List.foldl_cons,Nat.zero_xor]
    rw [ih (n ^^^ mask z),ih (mask z),Nat.xor_assoc]

private theorem index_ks (ks : List Nat) : (List.range ks.length).map
    (fun i => ks.toArray[i]?.getD 0) = ks := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_range,h₂]

theorem signature_of_trace {m : Nat} {sh : List Shape} {ys : List Occupancy}
    {a b : List Nat} {ps : List (Nat×Nat)}
    (h : Trace (strongLayout m sh ys a b) (List.range (a.length+b.length)) [] ps) :
    signature true a = signature false b := by
  let ks := capKeys true a ++ capKeys false b
  have lk : ks.length=a.length+b.length := by simp [ks]
  have t := trace_key_parity h 0
  change (List.range (a.length+b.length)).foldl (fun x i => x ^^^ mask (ks.toArray[i]?.getD 0)) 0 = 0 at t
  rw [← lk] at t
  have t' : ((List.range ks.length).map (fun i => ks.toArray[i]?.getD 0)).foldl
      (fun x i => x ^^^ mask i) 0 = 0 := by simpa only [List.foldl_map] using t
  rw [index_ks] at t'
  change (capKeys true a ++ capKeys false b).foldl _ 0 = 0 at t'
  rw [List.foldl_append,fold_xor] at t'
  change signature true a ^^^ signature false b=0 at t'
  have hx := congrArg (fun x : Nat => signature true a ^^^ x) t'
  simpa [← Nat.xor_assoc] using hx.symm

/-- Existing geometric small-cut/length test is not altered by adding keys. -/
@[simp] theorem strong_leaf {m : Nat} {sh : List Shape} {ys : List Occupancy}
    {a b : List Nat} {ps : List (Nat×Nat)} :
    leaf (strongLayout m sh ys a b) ps = leaf (layout m sh ys a b) ps := rfl

def allowed (ys : List Occupancy) : Bool :=
  (List.range (min (source ys) (target ys)+1)).any fun c => portTest ys c && longTest ys c

def joinedTest (m : Nat) (sh : List Shape) (ys : List Occupancy) (a b : List Nat) : Bool :=
  let L := strongLayout m sh ys a b
  pairSearch L (L.k / 2) (List.range L.k) []

theorem joined_of_trace {m : Nat} {sh : List Shape} {ys : List Occupancy}
    {a b : List Nat} {ps : List (Nat×Nat)}
    (h : Trace (strongLayout m sh ys a b) (List.range (a.length+b.length)) [] ps)
    (hl : leaf (layout m sh ys a b) ps=true) : joinedTest m sh ys a b=true := by
  have ev := trace_even h
  simp only [List.length_range] at ev
  change pairSearch _ ((a.length+b.length)/2) (List.range (a.length+b.length)) [] = true
  exact search_complete h (by simp only [List.length_range]; omega) (by simpa using hl)

#print axioms choose_reading
#print axioms signature_of_trace
#print axioms joined_of_trace
end CurvedJ3.AuditGap
