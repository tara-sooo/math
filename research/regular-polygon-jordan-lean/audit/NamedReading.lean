import audit.NamedCaps
import audit.GapReading

/-! The cap colors are names of genuine complement regions. Choose those
names in the required weak-table order exactly once, then read both rims
with the same names. Flat allocation and both numerical cap-word premises
are outputs. Each reindexed word is also a dihedral reading of the *actual*
sites, so this lemma does not assert the invariance of any opaque checker. -/
namespace CurvedJ3.AuditNamedCaps
open AuditGap AuditPort

def siteOcc {α : Type*} [DecidableEq α] (S T : List (α×Bool)) (f : α→Shape) (x : α) : Occupancy :=
  ⟨S.count (x,true)+S.count (x,false),T.count (x,true)+T.count (x,false),(f x).negative⟩

private theorem chosen_allocation {α : Type*} [DecidableEq α] (ns : List α)
    (S T : List (α×Bool)) (f : α→Shape)
    (r : ∀ i∈ns,(f i).r=S.count (i,true)) (v : ∀ i∈ns,(f i).v=T.count (i,true))
    (w : ∀ i∈ns,(f i).w=S.count (i,false)+T.count (i,false)) :
    List.Forall₂ (fun x y => ∃ k≤x.w, split x k=y) (ns.map f) (ns.map (siteOcc S T f)) := by
  induction ns with
  | nil => exact List.Forall₂.nil
  | cons i ns ih =>
    apply List.Forall₂.cons
    · refine ⟨S.count (i,false),?_,?_⟩
      · rw [w i (by simp)]; omega
      · simp [split,siteOcc,r i (by simp),v i (by simp),w i (by simp)]
    · exact ih (fun i hi=>r i (by simp [hi])) (fun i hi=>v i (by simp [hi])) (fun i hi=>w i (by simp [hi]))

private theorem chosen_reading {α : Type*} [DecidableEq α] (ns : List α)
    (sites : List (α×Bool)) (nd : ns.Nodup) (cover : ∀ p∈sites,p.1∈ns)
    (f : α→Shape) (o : α→Occupancy) (left : Bool)
    (tips : ∀ i∈ns,(if left then (f i).r else (f i).v)=sites.count (i,true))
    (sizes : ∀ i∈ns,(if left then (o i).s else (o i).t)=sites.count (i,true)+sites.count (i,false))
    (start : ∃ i,sites.head?=some (i,true)) :
    ∃ a∈readings (sites.map (encode ns)),a∈capWords (quotas (ns.map f) (ns.map o) left) ∧ canonical a=true := by
  obtain ⟨accounts,len⟩ := accounts_actual_sites ns sites nd cover f o left tips sizes
  apply choose_accounted_reading _ accounts len
  obtain ⟨i,hi⟩ := start
  cases sites with
  | nil => simp at hi
  | cons x xs =>
    simp only [List.head?_cons,Option.some.injEq] at hi
    subst x
    simp [tipStart,encode,Nat.add_mod]

theorem choose_both_named_caps {α : Type*} [DecidableEq α]
    (cs : List α) (S T : List (α×Bool)) (f : α→Shape) {wanted : List Shape}
    (p : (cs.map f).Perm wanted) (nd : cs.Nodup)
    (sourceCover : ∀ z∈S,z.1∈cs) (targetCover : ∀ z∈T,z.1∈cs)
    (r : ∀ i∈cs,(f i).r=S.count (i,true)) (v : ∀ i∈cs,(f i).v=T.count (i,true))
    (w : ∀ i∈cs,(f i).w=S.count (i,false)+T.count (i,false))
    (sourceStart : ∃ i,S.head?=some (i,true)) (targetStart : ∃ i,T.head?=some (i,true)) :
    ∃ ns : List α, ns.Perm cs ∧ ns.map f=wanted ∧
      List.Forall₂ (fun x y => ∃ k≤x.w, split x k=y) wanted (ns.map (siteOcc S T f)) ∧
      ∃ a∈readings (S.map (encode ns)), ∃ b∈readings (T.map (encode ns)),
        a∈capWords (quotas wanted (ns.map (siteOcc S T f)) true) ∧ canonical a=true ∧
        b∈capWords (quotas wanted (ns.map (siteOcc S T f)) false) ∧ canonical b=true := by
  obtain ⟨ns,perm,sh⟩ := choose_named_rows f p
  have N := perm.nodup_iff.mpr nd
  have rs (i : α) (hi : i∈ns) := r i (perm.mem_iff.mp hi)
  have vs (i : α) (hi : i∈ns) := v i (perm.mem_iff.mp hi)
  have ws (i : α) (hi : i∈ns) := w i (perm.mem_iff.mp hi)
  obtain ⟨a,ar,aw,ac⟩ := chosen_reading ns S N (fun z hz=>perm.mem_iff.mpr (sourceCover z hz)) f (siteOcc S T f) true rs (fun _ _=>rfl) sourceStart
  obtain ⟨b,br,bw,bc⟩ := chosen_reading ns T N (fun z hz=>perm.mem_iff.mpr (targetCover z hz)) f (siteOcc S T f) false vs (fun _ _=>rfl) targetStart
  exact ⟨ns,perm,sh,sh ▸ chosen_allocation ns S T f rs vs ws,a,ar,b,br,sh ▸ aw,ac,sh ▸ bw,bc⟩

#print axioms choose_both_named_caps
end CurvedJ3.AuditNamedCaps
