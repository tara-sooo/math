import CurvedDudeney.Delta.EnumerationFree.StripCore

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open EnumerationFree
open scoped Classical

section FiniteOrbit

theorem iterate_relation_path {X : Type} (f : X → X) (x : X) (n : ℕ) :
    Relation.ReflTransGen (fun a b => f a=b) x (iterateMap f n x) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail rfl

theorem permutation_step_reverse {X : Type} [Fintype X] (p : Equiv.Perm X)
    (x : X) : Relation.ReflTransGen (fun a b => p a=b) (p x) x := by
  obtain ⟨n,hn,hx⟩ := iterateMap_periodic p p.injective x
  cases n with
  | zero => omega
  | succ n =>
    have he : iterateMap p n (p x)=x := by
      calc
        _ = iterateMap p n (iterateMap p 1 x) := rfl
        _ = iterateMap p (n+1) x := (iterateMap_add p n 1 x).symm
        _ = x := hx
    simpa only [he] using iterate_relation_path p (p x) n

theorem permutation_path_symmetric {X : Type} [Fintype X] (p : Equiv.Perm X) :
    ∀ ⦃x y : X⦄, Relation.ReflTransGen (fun a b => p a=b) x y →
      Relation.ReflTransGen (fun a b => p a=b) y x := by
  intro x y h
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    have hr := permutation_step_reverse p a
    rw [hab] at hr
    exact hr.trans ih

theorem path_closure_idempotent {X : Type} (R : X → X → Prop) (a b : X) :
    Relation.ReflTransGen (Relation.ReflTransGen R) a b ↔
      Relation.ReflTransGen R a b := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.trans h
  · exact Relation.ReflTransGen.single

end FiniteOrbit

section Ribbon
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  (E : ExteriorData S)

/-- Start and end flags in the actual global exterior order. -/
def exteriorFlag (i : Fin (2*E.m)) (b : Bool) : RibbonFlag S.diagram :=
  ((E.leaf i).val,if b then !globalStartBit S (E.leaf i).val
    else globalStartBit S (E.leaf i).val)

/-- Switch across an internal twin using its actual endpoint bit, or
at the exterior vertex using the predecessor/successor of the actual
cap order. This includes every occurrence, also those on closed paths. -/
def ribbonSwitch (f : RibbonFlag S.diagram) : RibbonFlag S.diagram :=
  if h : S.overlap.twin f.1=f.1 then
    let i := E.leaf.symm ⟨f.1,h⟩
    if f.2=globalStartBit S f.1 then exteriorFlag E (E.next.symm i) true
    else exteriorFlag E (E.next i) false
  else (S.overlap.twin f.1,if S.overlap.flip f.1 then !f.2 else f.2)

theorem ribbonSwitch_internal (f : RibbonFlag S.diagram)
    (h : S.overlap.twin f.1≠f.1) :
    ribbonSwitch E f=(S.overlap.twin f.1,if S.overlap.flip f.1 then !f.2 else f.2) := by
  simp [ribbonSwitch,h]

theorem ribbonSwitch_start (i : Fin (2*E.m)) :
    ribbonSwitch E (exteriorFlag E i false)=exteriorFlag E (E.next.symm i) true := by
  have h := (E.leaf i).property
  simp [ribbonSwitch,exteriorFlag,h]

theorem ribbonSwitch_end (i : Fin (2*E.m)) :
    ribbonSwitch E (exteriorFlag E i true)=exteriorFlag E (E.next i) false := by
  have h := (E.leaf i).property
  have hn : (!globalStartBit S (E.leaf i).val)≠globalStartBit S (E.leaf i).val := by
    cases globalStartBit S (E.leaf i).val <;> decide
  simp [ribbonSwitch,exteriorFlag,h,hn]

theorem exteriorFlag_covers (f : RibbonFlag S.diagram)
    (h : S.overlap.twin f.1=f.1) : ∃ i b, exteriorFlag E i b=f := by
  let i := E.leaf.symm ⟨f.1,h⟩
  have hi : (E.leaf i).val=f.1 :=
    congrArg Subtype.val (E.leaf.apply_symm_apply ⟨f.1,h⟩)
  rcases f with ⟨e,b⟩
  change (E.leaf i).val=e at hi
  cases hb : globalStartBit S e <;> cases b
  · exact ⟨i,false,by simp [exteriorFlag,hi,hb]⟩
  · exact ⟨i,true,by simp [exteriorFlag,hi,hb]⟩
  · exact ⟨i,true,by simp [exteriorFlag,hi,hb]⟩
  · exact ⟨i,false,by simp [exteriorFlag,hi,hb]⟩

theorem ribbonSwitch_involutive : Function.Involutive (ribbonSwitch E) := by
  intro f
  by_cases h : S.overlap.twin f.1=f.1
  · obtain ⟨i,b,rfl⟩ := exteriorFlag_covers E f h
    cases b
    · rw [ribbonSwitch_start,ribbonSwitch_end,Equiv.apply_symm_apply]
    · rw [ribbonSwitch_end,ribbonSwitch_start,Equiv.symm_apply_apply]
  · have h' : S.overlap.twin (S.overlap.twin f.1)≠S.overlap.twin f.1 := by
      rw [S.overlap.involution f.1]
      exact Ne.symm h
    rw [ribbonSwitch_internal E f h]
    rw [ribbonSwitch_internal E _ h']
    simp only [S.overlap.involution f.1,S.overlap.bitSymmetric f.1]
    rcases f with ⟨e,b⟩
    cases S.overlap.flip e <;> cases b <;> rfl

def ribbonSwitchPerm : Equiv.Perm (RibbonFlag S.diagram) :=
  ⟨ribbonSwitch E,ribbonSwitch E,ribbonSwitch_involutive E,ribbonSwitch_involutive E⟩

def ribbonCross (f : RibbonFlag S.diagram) : RibbonFlag S.diagram :=
  (congruent f.1,f.2)

theorem ribbonCross_involutive : Function.Involutive
    (ribbonCross (S := S) : RibbonFlag S.diagram → RibbonFlag S.diagram) := by
  rintro ⟨e,b⟩
  exact Prod.ext (congruent_involutive e) rfl

def ribbonCrossPerm : Equiv.Perm (RibbonFlag S.diagram) :=
  ⟨ribbonCross (S := S),ribbonCross (S := S),
    ribbonCross_involutive (S := S),ribbonCross_involutive (S := S)⟩

def ribbonCircuit : Equiv.Perm (RibbonFlag S.diagram) :=
  (ribbonCrossPerm (S := S)).trans (ribbonSwitchPerm E)

/-- The whole shared ribbon-incidence record, with actual permutations
and exact finite orbit classes. No assumption about an exterior leaf
on every occurrence component is imposed. -/
def certifiedRibbonIncidence : RibbonIncidence E := by
  letI : Fintype Placement := Fintype.ofEquiv Bool
    ⟨(fun b => if b then .target else .source),
      (fun p => match p with | .source => false | .target => true),
      (by intro b; cases b <;> rfl), (by intro p; cases p <;> rfl)⟩
  let p := ribbonCircuit E
  let Q := finiteRelationClasses (Relation.ReflTransGen (fun a b => p a=b))
    (permutation_path_symmetric p)
  refine ⟨ribbonSwitchPerm E,ribbonSwitch_involutive E,ribbonSwitch_internal E,
    ?_,p,?_,Q.count,Q.index,Q.onto,?_⟩
  · intro i
    exact ribbonSwitch_start E i
  · intro f
    rfl
  · intro f g
    exact (Q.exactClass f g).trans (path_closure_idempotent (fun a b => p a=b) f g)

end Ribbon
end CurvedDudeney.Delta
