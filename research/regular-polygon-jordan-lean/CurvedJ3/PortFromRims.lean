import CurvedJ3.PairedCaps
import Mathlib.Data.List.Nodup

/-!
# The full port predicate from two matched boundary cycles

Inputs describe the physical matching, an ordering of its finitely many
complement colors, each disk's projected boundary path, and connectedness:
if the caps have no direct band, at least one complement visits both. The
predicate used by the finite solver is derived, not assumed.
-/
namespace CurvedJ3.PairedCaps
open AuditPort

def occupy {α : Type*} [DecidableEq α] (S T : List α) (bad : α→Bool) (a : α) : Occupancy :=
  ⟨gapCount a S,gapCount a T,bad a⟩

private theorem gap_pos {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    0<gapCount a l ↔ a∈l := by simp [gapCount,Function.comp_def]

private theorem gap_cons {α : Type*} [DecidableEq α] (a x : α) (xs : List α) :
    gapCount a (x::xs)=gapCount a xs+(if a=x then 1 else 0) := by
  by_cases e:a=x <;> simp [gapCount,List.countP_cons,e,eq_comm]

private def onLabels {α : Type*} [DecidableEq α] (cs l : List α) :=
  (cs.map (fun a => gapCount a l)).sum

private theorem indicators {α : Type*} [DecidableEq α] (cs : List α) (a : α) (nd : cs.Nodup) :
    (cs.map (fun c => if c=a then (1:ℕ) else 0)).sum =
      (if a∈cs then 1 else 0) := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp nd
    have h := ih hnd
    by_cases e:x=a
    · subst x
      simp [hn,h]
    · have en : a≠x := Ne.symm e
      simp [e,en,h]

private theorem on_cons {α : Type*} [DecidableEq α] (cs : List α) (a : α) (xs : List α) :
    onLabels cs (a::xs) = onLabels cs xs + (cs.map (fun c => if c=a then (1:ℕ) else 0)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [onLabels,List.map_cons,List.sum_cons,gap_cons] at *
    omega

private theorem selected_mass {α : Type*} [DecidableEq α] {cs : List α} (nd : cs.Nodup)
    (p : α→Bool) (l : List α) (hc : ∀ a∈l, a∈cs) :
    onLabels (cs.filter p) l=l.countP p := by
  induction l with
  | nil =>
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      by_cases e:p c=true <;> simp_all [onLabels,gapCount]
  | cons a xs ih =>
    have ha := hc a (by simp)
    have hx := ih (fun x h => hc x (by simp [h]))
    rw [on_cons,hx,indicators _ _ (nd.filter _)]
    by_cases e:p a=true <;> simp [List.countP_cons,ha,e]

private theorem marked_val {α : Type*} [DecidableEq α] (S T : List α) (a : α) :
    marked S T a = decide (a∈S ∧ a∈T) := rfl

private theorem is_mixed {α : Type*} [DecidableEq α] (S T : List α) (bad : α→Bool) (a : α) :
    mixed (occupy S T bad a)=marked S T a := by
  apply Bool.eq_iff_iff.mpr
  simp [marked_val,mixed,occupy,gap_pos]

private theorem eligible_eq {α : Type*} [DecidableEq α] (S T cs : List α) (bad : α→Bool) :
    eligible (cs.map (occupy S T bad)) = (cs.filter (marked S T)).map (occupy S T bad) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases e:marked S T c=true <;>
      simpa [eligible,List.filter_cons,is_mixed,e] using congrArg (fun x => if marked S T c then occupy S T bad c::x else x) ih

private theorem path_crosses {α : Type*} [DecidableEq α] {P : List (Occ α × Occ α)} (a : α)
    (hp : Relation.ReflTransGen (ColorStep P a) true false) : 0<crossNumber P := by
  by_contra h
  have hz : crossNumber P=0 := by omega
  change (P.map (fun p => if p.1.cap=p.2.cap then 0 else 1)).sum=0 at hz
  have eqtag (p : Occ α × Occ α) (h : p∈P) : p.1.cap=p.2.cap := by
    by_contra hne
    have h1 : (1:ℕ) ∈ P.map (fun p => if p.1.cap=p.2.cap then 0 else 1) :=
      List.mem_map.mpr ⟨p,h,by simp [hne]⟩
    have e := (List.sum_eq_zero_iff_forall_eq_nat.mp hz) 1 h1
    omega
  have step {s t : Bool} (h : ColorStep P a s t) : s=t := by
    rcases h with h|⟨p,hp,hh,⟨hs,ht⟩|⟨hs,ht⟩⟩
    · exact h
    · rw [hs,ht,eqtag p hp]
    · rw [hs,ht,eqtag p hp]
  have same {s t : Bool} (h : Relation.ReflTransGen (ColorStep P a) s t) : s=t := by
    induction h with
    | refl => rfl
    | tail _ hz ih => exact ih.trans (step hz)
  exact Bool.noConfusion (same hp)

/-- All conditions tested in `AuditPort.portTest`, using only actual matched
cap intervals and a projected boundary path for each mixed nonnegative color.
The zero-band connectivity premise follows topologically from
`CapCover.bridge_of_closed_cover` once the cap neighborhoods have been built. -/
theorem portTest_of_matching {α : Type*} [DecidableEq α] (S T cs : List α)
    (bad : α → Bool) {P : List (Occ α × Occ α)} (hm : Matches S T P)
    (nd : cs.Nodup) (hS : ∀ a∈S, a∈cs) (hT : ∀ a∈T, a∈cs)
    (nS : 2≤S.length) (nT : 2≤T.length)
    (disk : ∀ a∈cs, a∈S → a∈T → bad a=false → Relation.ReflTransGen (ColorStep P a) true false)
    (bridge : crossNumber P=0 → ∃ a∈S, a∈T) :
    portTest (cs.map (occupy S T bad)) (crossNumber P) = true := by
  classical
  let ys := cs.map (occupy S T bad)
  let u := eligible ys
  let c := crossNumber P
  have allS : source ys=S.length := by
    have h := selected_mass nd (fun _ => true) S hS
    simpa [source,ys,occupy,onLabels,Function.comp_def] using h
  have allT : target ys=T.length := by
    have h := selected_mass nd (fun _ => true) T hT
    simpa [target,ys,occupy,onLabels,Function.comp_def] using h
  have someS : source u=(S.map (marked S T)).countP id := by
    change source (eligible (cs.map (occupy _ _ _)))=_
    rw [eligible_eq]
    simpa [source,occupy,onLabels,Function.comp_def] using selected_mass nd (marked S T) S hS
  have someT : target u=(T.map (marked S T)).countP id := by
    change target (eligible (cs.map (occupy _ _ _)))=_
    rw [eligible_eq]
    simpa [target,occupy,onLabels,Function.comp_def] using selected_mass nd (marked S T) T hT
  have mem_u {y : Occupancy} (hy : y∈u) : ∃ a∈cs, a∈S ∧ a∈T ∧ occupy S T bad a=y := by
    change y∈eligible (cs.map (occupy _ _ _)) at hy
    rw [eligible_eq] at hy
    obtain ⟨a,ha,hay⟩ := List.mem_map.mp hy
    obtain ⟨hacs,ham⟩ := List.mem_filter.mp ha
    rw [marked_val] at ham
    obtain ⟨haS,haT⟩ := of_decide_eq_true ham
    exact ⟨a,hacs,haS,haT,hay⟩
  have nz_or_neg : (c != 0 || (u.any Occupancy.negative && u.all Occupancy.negative))=true := by
    by_cases hz:c=0
    · have forced (a : α) (hc : a∈cs) (hs : a∈S) (ht : a∈T) : bad a=true := by
        cases e:bad a
        · have p := path_crosses a (disk a hc hs ht e)
          change crossNumber P=0 at hz
          omega
        · rfl
      obtain ⟨a,as',at'⟩ := bridge hz
      have ac := hS a as'
      have hm1 : marked S T a=true := by simp [marked_val,as',at']
      have am : occupy S T bad a∈u := by
        change _∈eligible (cs.map (occupy _ _ _))
        rw [eligible_eq]
        exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ac,hm1⟩,rfl⟩
      have any : u.any Occupancy.negative=true := List.any_eq_true.mpr ⟨_,am,forced a ac as' at'⟩
      have all : u.all Occupancy.negative=true := by
        apply List.all_eq_true.mpr; intro y hy
        obtain ⟨a,ac,as',at',rfl⟩ := mem_u hy
        exact forced a ac as' at'
      simp [hz,any,all]
    · simp [hz]
  have two_or_mult : (2≤c || u.all (fun y => y.negative || (1<y.s && 1<y.t)))=true := by
    by_cases hc:2≤c
    · simp [hc]
    · have H : u.all (fun y => y.negative || (1<y.s && 1<y.t))=true := by
        apply List.all_eq_true.mpr; intro y hy
        obtain ⟨a,ac,haS,haT,rfl⟩ := mem_u hy
        cases e:bad a with
        | true => simp [occupy,e]
        | false =>
          have path := disk a ac haS haT e
          have ps := (gap_pos a S).mpr haS
          have pt := (gap_pos a T).mpr haT
          have hlargeS : 1<gapCount a S := by
            by_contra hn
            have z := two_bands_of_connected_single_gap hm true a (by simpa using (show gapCount a S=1 by omega)) (by simpa using nS) path
            exact hc z
          have hlargeT : 1<gapCount a T := by
            by_contra hn
            have z := two_bands_of_connected_single_gap hm false a (by simpa using (show gapCount a T=1 by omega)) (by simpa using nT) path
            exact hc z
          simp [occupy,e,hlargeS,hlargeT]
      simp [H]
  obtain ⟨pS,pT,bS,bT⟩ := cross_parity_and_bounds hm
  have A1 : (c%2 == source ys%2)=true := by
    apply beq_iff_eq.mpr; rw [allS]; exact pS
  have A2 : (c%2 == target ys%2)=true := by
    apply beq_iff_eq.mpr; rw [allT]; exact pT
  have A3 : decide (c≤capBound (source u) (source ys))=true := by
    apply decide_eq_true; rw [someS,allS]; exact bS
  have A4 : decide (c≤capBound (target u) (target ys))=true := by
    apply decide_eq_true; rw [someT,allT]; exact bT
  change ((c%2 == source ys%2) && (c%2 == target ys%2) &&
    decide (c≤capBound (source u) (source ys)) && decide (c≤capBound (target u) (target ys)) &&
    (c != 0 || (u.any Occupancy.negative && u.all Occupancy.negative)) &&
    (2≤c || u.all (fun y => y.negative || (1<y.s && 1<y.t)))) = true
  simp only [A1,A2,A3,A4,nz_or_neg,two_or_mult,Bool.true_and]

/-- The color histogram of a rim uses each of its gaps exactly once. -/
theorem sum_gapCounts {α : Type*} [DecidableEq α] {cs : List α} (nd : cs.Nodup)
    (l : List α) (h : ∀ a∈l,a∈cs) : (cs.map (fun c => gapCount c l)).sum=l.length := by
  simpa [onLabels] using selected_mass nd (fun _ => true) l h

theorem occupancy_totals {α : Type*} [DecidableEq α] (S T cs : List α) (bad : α→Bool)
    (nd : cs.Nodup) (hS : ∀ a∈S,a∈cs) (hT : ∀ a∈T,a∈cs) :
    source (cs.map (occupy S T bad)) = S.length ∧ target (cs.map (occupy S T bad))=T.length := by
  constructor
  · simpa [source,occupy,Function.comp_def] using sum_gapCounts nd S hS
  · simpa [target,occupy,Function.comp_def] using sum_gapCounts nd T hT

end CurvedJ3.PairedCaps
