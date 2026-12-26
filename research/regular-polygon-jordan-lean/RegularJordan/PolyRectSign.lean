import RegularJordan.PolyVisitSign
import RegularJordan.CollarFlags

/-! The geometric mark in the angular ledger, evaluated on the *actual*
two ends by Rect.matching. A single reversal of all signs of an owner
(e.g. in a reflected placement) cannot disturb the opposite endpoint
signs. This does not hypothesize a matching or an orientation of slots. -/
noncomputable section
namespace RegularJordan.ActualSlots.PhysicalRead
open Set CurvedDudeney RegularPolygonJordan.Dynamics
open CurvedJ3.PolyReplace.MarkedSide
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

def rawAlong (v : Visit d) : Bool := (model d v.owner ⟨⟨v,rfl⟩⟩).sense ⟨v,rfl⟩
theorem rawAlong_owner (v : Visit d) {i : Fin 3} (hi : v.owner=i)
    (non : Nonempty (Index d i)) : rawAlong v=(model d i non).sense ⟨v,hi⟩ := by
  subst i; rfl

def rawEnd (a : Rect.R d × Bool) : Bool :=
  let v := Rect.matching d a
  decide (v.2=rawAlong v.1)

theorem rect_remains (z : Rect.R d) : (Rect.arc z).carrier⊆remaining d z.val.1 := by
  intro y hy
  exact (parts d z.val.1).cover.le (mem_iUnion.mpr ⟨z.val.2,(Rect.spec z).1.ge hy⟩)

theorem tip_mark (z : Rect.R d) (e : Bool) : Rect.tip (z,e) ∈ marks' d z.val.1 := by
  cases e
  · exact mark_mem (Rect.spec z).2.1
  · exact mark_mem (Rect.spec z).2.2.1

theorem tip_arc (z : Rect.R d) (e : Bool) :
    Schoenflies.IsArcBetween (Rect.arc z).carrier (Rect.tip (z,e)) (Rect.tip (z,!e)) := by
  cases e
  · exact Alpha.arc_upstream _
  · exact (Alpha.arc_upstream _).reverse

theorem read_end (z : Rect.R d) (e : Bool) :
    rawEnd (z,e)=decide ((model d z.val.1 z.property).drawing.Leaves
      (Rect.tip (z,e)) (Rect.arc z).carrier) := by
  let f := Rect.matching d (z,e)
  have hk : Flags.key f=Rect.key (z,e) := (Rect.actual (z,e)).choose_spec
  have owner : f.1.owner=z.val.1 := congrArg Prod.fst hk
  let v : Index d z.val.1 := ⟨f.1,owner⟩
  have matchPoint : Rect.tip (z,e)=if f.2 then v.1.right else v.1.left := by
    have eq := (congrArg Prod.snd hk).symm
    cases h : f.2 <;>
      simpa only [Flags.key,Rect.key,Flags.time,v,h,Bool.false_eq_true,if_false,if_true,
        Visit.left,Visit.right] using eq
  change decide (f.2=rawAlong f.1)=_
  rw [rawAlong_owner f.1 owner z.property]
  exact (model d z.val.1 z.property).at_tip (tip_arc z e) (rect_remains z)
    (tip_mark z e) (tip_mark z (!e)) v f.2 matchPoint

theorem raw_pair (z : Rect.R d) : rawEnd (z,false)≠rawEnd (z,true) := by
  rw [read_end,read_end]
  let M := model d z.val.1 z.property
  have h := M.drawing.old_arc_ends (tip_arc z false)
    (fun _ ht => (rect_remains z ht).1) (tip_mark z false) (tip_mark z true)
  change decide (M.drawing.Leaves (Rect.tip (z,false)) _)≠
    decide (M.drawing.Leaves (Rect.tip (z,true)) _)
  change M.drawing.Leaves (Rect.tip (z,false)) (Rect.arc z).carrier ↔
    ¬M.drawing.Leaves (Rect.tip (z,true)) (Rect.arc z).carrier at h
  by_cases hh : M.drawing.Leaves (Rect.tip (z,false)) (Rect.arc z).carrier
  · simp [hh,h.mp hh]
  · have yes := Classical.not_not.mp (fun hn => hh (h.mpr hn))
    simp [hh,yes]

def along (flip : Fin 3→Bool) (v : Visit d) : Bool := if flip v.owner then !rawAlong v else rawAlong v

theorem flipped_end (flip : Fin 3→Bool) (p : Pieces d) (z : Rect.Ends p) :
    Collar.enter (along (d:=d) flip) p z =
      if flip z.1.val.val.1 then !rawEnd (Rect.full p z) else rawEnd (Rect.full p z) := by
  let f := Rect.matching d (Rect.full p z)
  have ow : f.1.owner=z.1.val.val.1 := congrArg Prod.fst (Rect.actual (Rect.full p z)).choose_spec
  change decide (f.2=if flip f.1.owner then !rawAlong f.1 else rawAlong f.1)=
    if flip z.1.val.val.1 then !(decide (f.2=rawAlong f.1)) else decide (f.2=rawAlong f.1)
  rw [ow]
  cases flip z.1.val.val.1 <;> cases f.2 <;> cases rawAlong f.1 <;> rfl

theorem actual_pair (flip : Fin 3→Bool) (p : Pieces d) (z : Rect.Selected p) :
    Collar.enter (along (d:=d) flip) p (z,false)≠Collar.enter (along (d:=d) flip) p (z,true) := by
  rw [flipped_end,flipped_end]
  change (if flip z.val.val.1 then !(rawEnd (z.val,false)) else rawEnd (z.val,false))≠
    (if flip z.val.val.1 then !(rawEnd (z.val,true)) else rawEnd (z.val,true))
  have ne := raw_pair z.val
  cases flip z.val.val.1 <;> cases h : rawEnd (z.val,false) <;> cases g : rawEnd (z.val,true) <;>
    simp_all

end RegularJordan.ActualSlots.PhysicalRead
#print axioms RegularJordan.ActualSlots.PhysicalRead.read_end
#print axioms RegularJordan.ActualSlots.PhysicalRead.actual_pair
