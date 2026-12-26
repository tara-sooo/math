import audit.GapWords
import Mathlib.Data.List.Perm.Basic

/-! Choose the *identities* of genuine complement components in table order
before assigning numeric colors. Equal projection rows cause no ambiguity:
the reordered objects themselves are retained, not just their occupancies. -/
namespace CurvedJ3.AuditNamedCaps
open AuditGap AuditPort

theorem choose_named_rows {α β : Type*} (row : α → β) {cs : List α} {target : List β}
    (p : (cs.map row).Perm target) : ∃ ds : List α, ds.Perm cs ∧ ds.map row=target := by
  have h := Eq.mpr (congrFun (congrFun (List.eq_map_comp_perm row) target) cs) p.symm
  obtain ⟨ds,hs,hp⟩ := h
  exact ⟨ds,hp,hs.symm⟩

def alphabet {α : Type*} (cs : List α) : List (α×Bool) :=
  cs.flatMap (fun i => [(i,false),(i,true)])

private theorem alphabet_mem {α : Type*} (cs : List α) (i : α) (t : Bool) :
    (i,t)∈alphabet cs ↔ i∈cs := by
  induction cs with
  | nil => simp [alphabet]
  | cons x xs ih =>
    change (i,t)∈((x,false)::(x,true)::alphabet xs) ↔ _
    cases t <;> simp_all

theorem alphabet_nodup {α : Type*} {cs : List α} (h : cs.Nodup) : (alphabet cs).Nodup := by
  induction cs with
  | nil => simp [alphabet]
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp h
    change ((x,false)::(x,true)::alphabet xs).Nodup
    simp [alphabet_mem,hx,ih hs]

def encode {α : Type*} [DecidableEq α] (cs : List α) (p : α×Bool) : Nat :=
  2*cs.idxOf p.1+p.2.toNat

theorem actual_code {α : Type*} [DecidableEq α] (cs : List α) (x : α) (t : Bool)
    (hx : x∈cs) : (alphabet cs).idxOf (x,t)=encode cs (x,t) := by
  induction cs with
  | nil => simp at hx
  | cons a as ih =>
    change ((a,false)::(a,true)::alphabet as).idxOf (x,t)=2*(a::as).idxOf x+t.toNat
    by_cases eq : a=x
    · subst a; cases t <;> simp
    · have h₁ : (a,false)≠(x,t) := fun e => eq (congrArg Prod.fst e)
      have h₂ : (a,true)≠(x,t) := fun e => eq (congrArg Prod.fst e)
      have ha : x∈as := (List.mem_cons.mp hx).resolve_left (Ne.symm eq)
      rw [List.idxOf_cons_ne _ h₁,List.idxOf_cons_ne _ h₂,List.idxOf_cons_ne _ eq,ih ha,encode]
      simp only [Nat.succ_eq_add_one]
      omega

private theorem quota_get (q : List Nat) (j : Nat) : classQuota q j=q[j]?.getD 0 := by
  induction q generalizing j with
  | nil => cases j <;> rfl
  | cons c q ih => cases j <;> simp [classQuota,ih]

private theorem count_sum_cons {α : Type*} [BEq α] [LawfulBEq α] (cs : List α) (a : α) (xs : List α) :
    (cs.map (fun c => (a::xs).count c)).sum=(cs.map (fun c => xs.count c)).sum+cs.count a := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    simp only [List.count_cons,beq_iff_eq]
    by_cases e : a=c
    · subst c; simp; omega
    · simp [e,Ne.symm e]; omega

private theorem count_sum {α : Type*} [BEq α] [LawfulBEq α] {labels w : List α} (nd : labels.Nodup)
    (cover : ∀ x∈w,x∈labels) : (labels.map (fun x => w.count x)).sum=w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [count_sum_cons,ih (fun i hi => cover i (by simp [hi])),nd.count,if_pos (cover a (by simp))]
    rfl

theorem named_accounts {α : Type*} [BEq α] [LawfulBEq α] {labels w : List α} (nd : labels.Nodup)
    (cover : ∀ x∈w,x∈labels) : Accounts (w.map labels.idxOf) (labels.map (fun x => w.count x)) := by
  intro j
  rw [quota_get]
  by_cases hj : j<labels.length
  · let a:=labels[j]
    have jam : labels.idxOf a=j := nd.idxOf_getElem j hj
    have am : a∈labels := List.getElem_mem hj
    have eq : (w.map labels.idxOf).count j=w.count a := by
      simp only [List.count_eq_countP,List.countP_map]
      apply List.countP_congr
      intro i _
      change (labels.idxOf i == j)=true ↔ (i == a)=true
      simp only [beq_iff_eq,←jam]
      simpa [eq_comm] using (List.idxOf_inj (y:=i) am)
    simpa [a,hj] using eq
  · have bound : ∀ j'∈w.map labels.idxOf,j'<labels.length := by
      intro i hi
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
      exact List.idxOf_lt_length_of_mem (cover v hv)
    have hn : j∉w.map labels.idxOf := fun hh => hj (bound _ hh)
    simp [List.count_eq_zero.mpr hn,List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)]

/-- Quotas of the actual numeric checker after naming the true sites. -/
theorem site_quotas {α : Type*} [DecidableEq α] (cs : List α) (sites : List (α×Bool))
    (f : α→Shape) (o : α→Occupancy) (left : Bool)
    (tips : ∀ x∈cs, (if left then (f x).r else (f x).v)=sites.count (x,true))
    (sizes : ∀ x∈cs, (if left then (o x).s else (o x).t)=sites.count (x,true)+sites.count (x,false)) :
    quotas (cs.map f) (cs.map o) left=(alphabet cs).map (fun x => sites.count x) := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    have ht:=tips a (by simp)
    have hs:=sizes a (by simp)
    have hr:=ih (fun x hx=>tips x (by simp [hx])) (fun x hx=>sizes x (by simp [hx]))
    change (if left then [(o a).s-(f a).r,(f a).r] else [(o a).t-(f a).v,(f a).v]) ++
      quotas (cs.map f) (cs.map o) left =
      sites.count (a,false)::sites.count (a,true)::(alphabet cs).map (fun x => sites.count x)
    rw [hr]
    cases left <;> simp_all

theorem accounts_actual_sites {α : Type*} [DecidableEq α] (cs : List α) (sites : List (α×Bool))
    (nd : cs.Nodup) (cover : ∀ p∈sites,p.1∈cs)
    (f : α→Shape) (o : α→Occupancy) (left : Bool)
    (tips : ∀ x∈cs, (if left then (f x).r else (f x).v)=sites.count (x,true))
    (sizes : ∀ x∈cs, (if left then (o x).s else (o x).t)=sites.count (x,true)+sites.count (x,false)) :
    Accounts (sites.map (encode cs)) (quotas (cs.map f) (cs.map o) left) ∧
    (sites.map (encode cs)).length=(quotas (cs.map f) (cs.map o) left).sum := by
  have co : ∀ p∈sites,p∈alphabet cs := fun ⟨i,t⟩ h => (alphabet_mem cs i t).2 (cover _ h)
  have codes : sites.map (alphabet cs).idxOf=sites.map (encode cs) :=
    List.map_congr_left fun ⟨i,t⟩ h => actual_code cs i t (cover _ h)
  rw [site_quotas cs sites f o left tips sizes,←codes]
  exact ⟨named_accounts (alphabet_nodup nd) co,by simpa using (count_sum (alphabet_nodup nd) co).symm⟩

#print axioms choose_named_rows
#print axioms accounts_actual_sites
end CurvedJ3.AuditNamedCaps
