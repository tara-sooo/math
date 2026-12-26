import RegularJordan.ActualMaterialRoute
import RegularJordan.MaterialTrail
import Mathlib.Algebra.BigOperators.Fin

/-! Traverse every selected physical visit exactly once on each chosen
true side of a band, with the original material coordinate. The finite
sum is valid for any named edge/fiber weight, not only for owners. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.MaterialRoute
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function Relation MaterialWing
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

def atIndex (B : Band d) (e : Bool) (k : ℕ) (hk : k<B.route.time) : ActualSlots.State d :=
  atVisit (⟨B,⟨k,hk⟩⟩ : Visit d) e

def firstState (B : Band d) (e : Bool) := atIndex B e 0 B.route.positive
def lastIndex (B : Band d) : Fin B.route.time := ⟨B.route.time-1,by have := B.route.positive; omega⟩
def lastState (B : Band d) (e : Bool) := flip (atIndex B e (lastIndex B).val (lastIndex B).isLt)

def prefixTrail (B : Band d) (e : Bool) (k : ℕ) (hk : k<B.route.time) :
    Trail d (firstState B e) (flip (atIndex B e k hk)) :=
  match k with
  | 0 => Trail.vert (.nil _)
  | k+1 =>
    let small : k<B.route.time := by omega
    let prev := prefixTrail B e k small
    let contact := next_site B e ⟨k,small⟩ ⟨k+1,hk⟩ rfl
    Trail.vert (prev.contact contact)

def actualTrail (B : Band d) (e : Bool) : Trail d (firstState B e) (lastState B e) :=
  prefixTrail B e (lastIndex B) (lastIndex B).isLt

theorem prefix_tally (B : Band d) (e : Bool) (k : ℕ) (hk : k<B.route.time)
    (f : ActualSlots.State d→ℤ) :
    (prefixTrail B e k hk).tally f=∑ j : Fin (k+1), f (atIndex B e j.val (by omega)) := by
  induction k with
  | zero => simp [prefixTrail,Trail.tally]
  | succ k ih =>
    have small : k<B.route.time := by omega
    rw [Fin.sum_univ_castSucc]
    change (prefixTrail B e k small).tally f+_=_+_
    rw [ih small]
    rfl

theorem tally_visits (B : Band d) (e : Bool) (f : ActualSlots.State d→ℤ) :
    (actualTrail B e).tally f=∑ j : Fin B.route.time,f (atVisit (⟨B,j⟩ : Visit d) e) := by
  have h : (lastIndex B).val+1=B.route.time := by
    change B.route.time-1+1=B.route.time
    have := B.route.positive
    omega
  exact (prefix_tally B e (lastIndex B).val (lastIndex B).isLt f).trans
    (Equiv.sum_comp (finCongr h) (fun j => f (atVisit (⟨B,j⟩ : Visit d) e)))

theorem first_site (B : Band d) (e : Bool) : site (firstState B e)=
    ((B.route.chart 0).1.1,B.route.point 0 (wholeTime B e)) := start_site _ _

theorem last_site (B : Band d) (e : Bool) : site (lastState B e)=
    ((B.route.chart (Fin.last B.route.time)).1.1,B.route.point (Fin.last B.route.time) (wholeTime B e)) := by
  rw [lastState,atIndex,end_site]
  have eq : (lastIndex B).succ=Fin.last B.route.time := by
    apply Fin.ext
    change B.route.time-1+1=B.route.time
    have := B.route.positive
    omega
  exact congrArg (fun t => ((B.route.chart t).1.1,B.route.point t (wholeTime B e))) eq

#print axioms tally_visits
#print axioms first_site
#print axioms last_site
end RegularJordan.ActualSlots.MaterialRoute
