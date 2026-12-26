import RegularJordan.MaterialBandTrail
import RegularJordan.ActualWingCover
import RegularJordan.MaterialTrailGraph
import Mathlib.Algebra.BigOperators.Fin
/-! The visits counted on the true band contours are *the two ends of
each individually numbered rectangle*. This equivalence is restricted
to a single component by the actual legal prefixes, not by the color
of a whole owner or its rigid motion. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.MaterialRoute
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function Relation MaterialWing
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

abbrev Sides (p : Pieces d) := {s : Band d × Bool // linked p (firstState s.1 s.2).slot}
abbrev Along (p : Pieces d) := (s : Sides p) × Fin s.val.1.route.time
abbrev Named (p : Pieces d) := {r : Visit d × Bool // linked p (atVisit r.1 r.2).slot}

theorem reached_iff (p : Pieces d) (B : Band d) (e : Bool) (j : Fin B.route.time) :
    linked p (firstState B e).slot ↔ linked p (atVisit (⟨B,j⟩ : Visit d) e).slot := by
  let walk := prefixTrail B e j j.isLt
  let last := flip (atIndex B e j j.isLt)
  exact ⟨fun h => walk_stays (c := last) h walk.legal,
    fun h => walk_stays (a := last) h walk.reverse.legal⟩

def toVisit (p : Pieces d) : Along p ≃ Named p where
  toFun u := ⟨(⟨u.1.1.1,u.2⟩,u.1.1.2),(reached_iff p _ _ _).mp u.1.2⟩
  invFun v := ⟨⟨(v.1.1.1,v.1.2),(reached_iff p _ _ _).mpr v.2⟩,v.1.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def byEnd (p : Pieces d) : Named p ≃ Rect.Ends p where
  toFun w := (⟨(number w.1.1 w.1.2).1,w.2⟩,(number w.1.1 w.1.2).2)
  invFun e := by
    let z := Rect.matching d (e.1.val,e.2)
    have eq : number z.1 z.2 = (e.1.val,e.2) := (Rect.matching d).symm_apply_apply _
    refine ⟨z, ?_⟩
    change linked p (number z.1 z.2).1.val
    rw [eq]
    exact e.1.2
  left_inv w := Subtype.ext ((Rect.matching d).apply_symm_apply w.val)
  right_inv e := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst ((Rect.matching d).symm_apply_apply (e.1.val,e.2))
    · exact congrArg (fun z : Rect.R d × Bool => z.2) ((Rect.matching d).symm_apply_apply (e.1.val,e.2))

def endState (p : Pieces d) (e : Rect.Ends p) : ActualSlots.State d :=
  atVisit (occurrence e.1.val e.2).1 (occurrence e.1.val e.2).2

theorem reindex (p : Pieces d) [Fintype (Sides p)] [Fintype (Rect.Selected p)]
    (w : ActualSlots.State d→ℤ) :
    ∑ s : Sides p, ∑ j : Fin s.1.1.route.time,w (atVisit (⟨s.1.1,j⟩ : Visit d) s.1.2) =
      ∑ e : Rect.Ends p,w (endState p e) := by
  let conv := (toVisit p).trans (byEnd p)
  let f := fun u : Along p => w (atVisit (⟨u.1.1.1,u.2⟩ : Visit d) u.1.1.2)
  calc
    _ = ∑ u : Along p,f u := (Fintype.sum_sigma f).symm
    _ = (∑ e : Rect.Ends p,f (conv.symm e)) := (conv.symm.sum_comp f).symm
    _ = _ := rfl

theorem end_slot (p : Pieces d) (e : Rect.Ends p) : (endState p e).slot=e.1.val.val := by
  let q := (e.1.val,e.2)
  exact congrArg (fun z : Rect.R d×Bool=>z.1.val) ((Rect.matching d).symm_apply_apply q)

theorem paired_edges (p : Pieces d) [Fintype (Sides p)] [Fintype (Rect.Selected p)] (e : Graph.Edge p) :
    Even (∑ s : Sides p,∑ j : Fin s.1.1.route.time,Graph.edgeWeight e (atVisit (⟨s.1.1,j⟩ : Visit d) s.1.2)) := by
  rw [reindex]
  change Even (∑ r : Rect.Selected p × Bool,Graph.edgeWeight e (endState p r))
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Graph.edgeWeight,end_slot,Finset.sum_add_distrib]
  exact ⟨_,rfl⟩

theorem actual_fibers (p : Pieces d) [Fintype (Sides p)] [Fintype (Rect.Selected p)] (i : Fin 3) (z : Plane) :
    (∑ s : Sides p,∑ j : Fin s.1.1.route.time,Graph.fiberWeight i z (atVisit (⟨s.1.1,j⟩ : Visit d) s.1.2)) =
    ∑ q : Rect.Selected p,((if fiber q.val false=(i,z) then 1 else 0:ℤ)+
      (if fiber q.val true=(i,z) then 1 else 0)) := by
  rw [reindex]
  change (∑ r : Rect.Selected p × Bool,Graph.fiberWeight i z (endState p r))=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Fintype.sum_bool,Graph.fiberWeight,end_slot,fiber,Prod.mk.injEq]
  change (if _ then _ else _)+(if _ then _ else _)=_
  ac_rfl

#print axioms reindex
#print axioms paired_edges
#print axioms actual_fibers
end RegularJordan.ActualSlots.MaterialRoute
