import audit.PhysicalPairs
import CurvedJ3.GapLongIndex
import Mathlib.Data.Fintype.EquivFin

/-! Full physical sides of the re-read rim correspond bijectively to its
checker rows. The only local input on the polygon's original side names is
that the two ports on either side of a *flat* vertex stay on the same side;
all original sides are used and their number is the tip count. We do not
align polygons' cyclic orientation, match their numbered sides by hand, or
pretend the integer row number is unchanged by a dihedral reading. -/
namespace CurvedJ3.AuditRim.Rows
open AuditGap GapLongIndex Function

def pref (a : List Nat) (j : Nat) := ((a.take j).map (fun v=>v%2)).sum
def numberTips (a : List Nat) := pref a a.length
def rowAt (a : List Nat) (i : Nat) := pref a (i+1)

@[simp] theorem pref_zero (a : List Nat) : pref a 0=0 := by simp [pref]

theorem pref_step (a : List Nat) (j : Nat) : pref a (j+1)=pref a j+digit a j%2 := by
  induction a generalizing j with
  | nil => simp [pref,digit]
  | cons v a ih =>
    cases j with
    | zero => simp [pref,digit]
    | succ j =>
      change v%2+pref a (j+1)=v%2+pref a j+digit a j%2
      rw [ih,Nat.add_assoc]

theorem pref_mono (a : List Nat) : Monotone (pref a) :=
  monotone_nat_of_le_succ (fun i => by rw [pref_step]; omega)

theorem rows_correct (a : List Nat) (k : Nat) (i : Fin a.length) :
    (rowNumbers k a)[i.val]?=some (k+rowAt a i.val) := by
  induction a generalizing k with
  | nil => exact Fin.elim0 i
  | cons v a ih =>
    obtain ⟨j,hj⟩ := i
    cases j with
    | zero => simp [rowNumbers,rowAt,pref]
    | succ j =>
      let q : Fin a.length := ⟨j,by simpa using hj⟩
      change (rowNumbers (k+v%2) a)[j]?=some (k+(v%2+pref a (j+1)))
      exact (ih (k+v%2) q).trans (by simp [q,rowAt,Nat.add_assoc])

private theorem first_pos (a : List Nat) (tip : tipStart a=true) : 0<pref a 1 := by
  cases a with
  | nil => simp [tipStart] at tip
  | cons v a => have h : v%2=1 := by simpa [tipStart] using tip
                simp [pref,h]

theorem row_pos (a : List Nat) (tip : tipStart a=true) (i : Nat) : 0<rowAt a i :=
  (first_pos a tip).trans_le (pref_mono a (by omega))

private theorem hit {f : Nat→Nat} (z : f 0=0) (little : ∀ i,f (i+1)≤f i+1)
    (k n : Nat) (hk : 0<k) (atEnd : k≤f n) : ∃ j<n,f (j+1)=k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases before : k≤f n
    · obtain ⟨j,hj,h⟩:=ih before; exact ⟨j,by omega,h⟩
    · exact ⟨n,by omega,by have := little n; omega⟩

def rowId (a : List Nat) (tip : tipStart a=true) (i : Fin a.length) : Fin (numberTips a) :=
  ⟨rowAt a i.val-1,by
    have lo := row_pos a tip i.val
    have hi : rowAt a i.val≤numberTips a := pref_mono a i.isLt
    omega⟩

theorem rowId_surj (a : List Nat) (tip : tipStart a=true) : Surjective (rowId a tip) := by
  intro q
  have en : q.val+1≤pref a a.length := q.isLt
  obtain ⟨j,hj,h⟩ := hit (pref_zero a) (fun i => by rw [pref_step]; omega)
    (q.val+1) a.length (by omega) en
  refine ⟨⟨j,hj⟩,Fin.ext ?_⟩
  change pref a (j+1)-1=q.val
  omega

private theorem stays {S : Type*} {N : Nat} (s : Fin N→S) (ord : Nat→Nat) (mono : Monotone ord)
    (next : ∀ (i : Nat) (hi : i+1<N), ord (i+1)=ord i →
      s ⟨i+1,hi⟩=s ⟨i,by omega⟩)
    {i j : Nat} (hi : i<N) (hj : j<N) (ij : i≤j) (eq : ord i=ord j) :
    s ⟨i,hi⟩=s ⟨j,hj⟩ := by
  induction j with
  | zero => have e : i=0 := by omega
            subst i; rfl
  | succ j ih =>
    by_cases e : i=j+1
    · subst i; rfl
    · have ij' : i≤j := by omega
      have e₀ := mono ij'
      have e₁ := mono (Nat.le_succ j)
      have mid : ord i=ord j := le_antisymm e₀ (e₁.trans_eq eq.symm)
      exact (ih (by omega) ij' mid).trans (next j hj (eq.symm.trans mid)).symm

/-- Local flat persistence and surjectivity suffice for both directions of
the correspondence, even with labels reordered or a reversed rim. -/
theorem row_side_equiv {S : Type*} [Fintype S] (a : List Nat) (tip₀ : tipStart a=true)
    (side : Fin a.length→S) (allSides : Surjective side)
    (total : numberTips a=Fintype.card S)
    (flat : ∀ (i : Nat) (hi : i+1<a.length),tip a (i+1)=false →
      side ⟨i+1,hi⟩=side ⟨i,by omega⟩) :
    ∃ e : Fin (numberTips a) ≃ S, ∀ i,e (rowId a tip₀ i)=side i := by
  classical
  let ord := rowAt a
  have mono : Monotone ord := fun _ _ h => pref_mono a (Nat.add_le_add_right h 1)
  have step (i : Nat) (hi : i+1<a.length) (eq : ord (i+1)=ord i) :
      side ⟨i+1,hi⟩=side ⟨i,by omega⟩ := by
    apply flat i hi
    have h : pref a ((i+1)+1)=pref a (i+1) := eq
    rw [pref_step] at h
    have zero : digit a (i+1)%2=0 := by omega
    simp [tip,zero]
  have same (i j : Fin a.length) (eq : rowId a tip₀ i=rowId a tip₀ j) : side i=side j := by
    have h := congrArg Fin.val eq
    change rowAt a i.val-1=rowAt a j.val-1 at h
    have lo := row_pos a tip₀ i.val
    have lj := row_pos a tip₀ j.val
    have sameOrd : ord i.val=ord j.val := by change rowAt a i.val=rowAt a j.val; omega
    rcases le_total i.val j.val with le|le
    · exact stays side ord mono step i.isLt j.isLt le sameOrd
    · exact (stays side ord mono step j.isLt i.isLt le sameOrd.symm).symm
  let first (j : Fin (numberTips a)) := (rowId_surj a tip₀ j).choose
  have fits j : rowId a tip₀ (first j)=j := (rowId_surj a tip₀ j).choose_spec
  let f (j : Fin (numberTips a)) := side (first j)
  have hom (i : Fin a.length) : f (rowId a tip₀ i)=side i := same _ _ (fits _)
  have onto : Surjective f := by
    intro v
    obtain ⟨i,rfl⟩ := allSides v
    exact ⟨_,hom i⟩
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,by simpa using total⟩
  exact ⟨Equiv.ofBijective f bij,hom⟩

private def tipSites (a : List Nat) := (List.range a.length).filter (tip a)

private theorem number_eq (a : List Nat) : numberTips a = a.countP (fun v=>v%2==1) := by
  simp only [numberTips,pref,List.take_length]
  induction a with
  | nil => rfl
  | cons v a ih =>
    rw [List.map_cons,List.sum_cons,ih,List.countP_cons]
    have m : v%2<2 := Nat.mod_lt _ (by decide)
    by_cases h : v%2=1 <;> simp [h] <;> omega

private theorem tipSites_length (a : List Nat) : (tipSites a).length=numberTips a := by
  have read : (List.range a.length).map (digit a)=a := by
    apply List.ext_getElem
    · simp
    · intro i h h'
      simp [digit,List.getElem?_eq_getElem h']
  rw [number_eq]
  calc
    (tipSites a).length = (List.range a.length).countP (tip a) :=
      (List.countP_eq_length_filter ..).symm
    _ = ((List.range a.length).map (digit a)).countP (fun v=>v%2==1) := by
      rw [List.countP_map]; rfl
    _ = _ := congrArg (List.countP (fun v : Nat => v%2==1)) read

theorem triangle_runs (a : List Nat) (tip₀ : tipStart a=true) (three : numberTips a=3) :
    ∃ s t u,TipOrder a s t u := by
  obtain ⟨x,y,z,e⟩ := List.length_eq_three.mp ((tipSites_length a).trans three)
  have eq (j : Nat) : j∈tipSites a ↔ j<a.length ∧ tip a j=true := by simp [tipSites]
  have tipzero : 0∈tipSites a := by
    apply (eq 0).2
    cases a with
    | nil => simp [tipStart] at tip₀
    | cons v vs => simpa [tip,digit,tipStart] using tip₀
  have order : (tipSites a).Pairwise (·<·) := List.Pairwise.filter _ List.pairwise_lt_range
  rw [e] at order tipzero
  have xy : x<y := (List.pairwise_cons.mp order).1 y (by simp)
  have yz : y<z := (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 z (by simp)
  have at0 : 0=x ∨ 0=y ∨ 0=z := by simpa using tipzero
  have hx : x=0 := by omega
  subst x
  have last : z<a.length := ((eq z).1 (e ▸ (by simp))).1
  have zy : y+(z-y)=z := by omega
  refine ⟨y,z-y,a.length-z,⟨by omega,by omega,by omega,by omega,?_⟩⟩
  intro i hi
  have h := (eq i).symm
  rw [e] at h
  simpa [hi,zy] using h

theorem measured_rows {S : Type*} [Fintype S] (a : List Nat) (tip₀ : tipStart a=true)
    (side : Fin a.length→S) (allSides : Surjective side)
    (total : numberTips a=Fintype.card S)
    (flat : ∀ (i : Nat) (hi : i+1<a.length),tip a (i+1)=false →
      side ⟨i+1,hi⟩=side ⟨i,by omega⟩)
    (len : Fin a.length→ℝ) (A : ℝ) [DecidableEq S]
    (mass : ∀ s : S,(∑ i,if side i=s then len i else 0)=A) (j : Fin (numberTips a)) :
    (∑ i,if rowId a tip₀ i=j then len i else 0)=A := by
  obtain ⟨e,he⟩ := row_side_equiv a tip₀ side allSides total flat
  rw [←mass (e j)]
  apply Finset.sum_congr rfl
  intro i _
  have cond : side i=e j ↔ rowId a tip₀ i=j := by rw [←he i]; exact e.apply_eq_iff_eq
  by_cases same : rowId a tip₀ i=j
  · rw [if_pos same,if_pos (cond.mpr same)]
  · rw [if_neg same,if_neg (fun h => same (cond.mp h))]

#print axioms measured_rows
#print axioms rows_correct
#print axioms row_side_equiv
#print axioms triangle_runs
end CurvedJ3.AuditRim.Rows
