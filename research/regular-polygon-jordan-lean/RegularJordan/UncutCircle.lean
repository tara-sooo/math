import RegularJordan.CircleBypass
import RegularJordan.EmbeddedLevel
import CurvedJ3.RibbonIncidence

/-! A genuine embedded circle in a horizontal component of the cut physical
diagram forces a positive graph rank. Connectedness used here is real
connectedness of the bypass arc; no walk once around the uncut owner is a
premise. The distinguished edge is a named nondegenerate subdivision arc. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.UncutCircle
open Set Schoenflies Incidence EmbeddedLevel CurvedJ3.RibbonIncidence
variable {V E : Type*} {s t : E → V}

theorem walkReach {u v : V} (w : Walk s t u v) : (graph s t).Reachable u v := by
  induction w with
  | nil => exact .refl _
  | forward e _ ih => exact ih.trans (end_reachable s t e)
  | back e _ ih => exact ih.trans (end_reachable s t e).symm

theorem same_color {u v : V} (w : Walk s t u v) (paint : V → Bool)
    (stable : ∀ i,paint (s i)=paint (t i)) : paint u=paint v := by
  induction w with
  | nil => rfl
  | forward e _ ih => exact ih.trans (stable e)
  | back e _ ih => exact ih.trans (stable e).symm

theorem rank_positive [Finite V] [Finite E]
    (pos : V → Plane) (inj : Function.Injective pos) (edge : E → Set Plane)
    (closed : ∀ e,IsClosed (edge e)) (connected : ∀ e,IsPreconnected (edge e))
    (at_vertex : ∀ v e,pos v∈edge e → v=s e ∨ v=t e)
    (touch : ∀ e f,e≠f → ∀ x∈edge e,x∈edge f → ∃ v,pos v=x)
    (allConn : ∀ a b, Nonempty (Walk s t a b))
    {C : Set Plane} (curve : IsJordanCurve C) (in_level : C ⊆ ⋃ i,patch pos edge i)
    (e : E) (proper : pos (s e) ≠ pos (t e))
    (on_edge : IsArcBetween (edge e) (pos (s e)) (pos (t e))) (sub : edge e ⊆ C) :
    0 < Nat.card E + 1 - Nat.card V := by
  classical
  obtain ⟨B,arc,subB,avoid⟩ := CircleBypass.alternative curve proper on_edge sub
  let D := {f : E // f≠e}
  let L (f : D) := s f.val
  let R (f : D) := t f.val
  let pieces (f : D) := edge f.val
  have cover : B ⊆ ⋃ i,patch pos pieces i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (in_level (subB hx))
    cases i with
    | inl a => exact mem_iUnion.mpr ⟨Sum.inl a,hi⟩
    | inr f =>
      by_cases h : f=e
      · subst f
        rcases avoid x hx hi with a|a
        · exact mem_iUnion.mpr ⟨Sum.inl (s e),a⟩
        · exact mem_iUnion.mpr ⟨Sum.inl (t e),a⟩
      · exact mem_iUnion.mpr ⟨Sum.inr (⟨f,h⟩ : D),hi⟩
  have realConnected : IsPreconnected B := by
    obtain ⟨f,hf,_,himage⟩ := arc.isArc
    rw [← himage]
    exact isPreconnected_Icc.image f hf
  have connects : cls L R (s e)=cls L R (t e) := slot_class (s:=L) (t:=R) pos inj pieces (fun f => closed f.1)
     (fun f => connected f.1) (fun v f hp => at_vertex v f.1 hp)
     (fun f g h x hf hg => touch f.1 g.1 (fun q => h (Subtype.ext q)) x hf hg)
     realConnected cover arc.left_mem arc.right_mem
  obtain ⟨w⟩ := cls_eq.mp connects
  letI : Nonempty V := ⟨s e⟩
  have conn : (graph s t).Connected := ⟨fun a b => (allConn a b).elim walkReach⟩
  have low := conn.card_vert_le_card_edgeSet_add_one
  have high := edge_card_le s t
  by_contra h
  have count : Nat.card E+1=Nat.card V := by omega
  obtain ⟨paint,sep,others⟩ := cuts_of_euler s t conn count e
  exact sep (same_color w paint (fun f => others f.1 f.2))

#print axioms rank_positive
end RegularJordan.UncutCircle
