import RegularJordan.ActualHorizontalRegionalFlux
import RegularJordan.ActualHorizontalFluxBase
/-! An arbitrary cap-boundary colour has identical values on the two
real intrinsic tips of each residual rectangle whenever the actual
vertical incidence graph is a tree. Whole slots (if any) contribute
zero, rather than receiving fictitious endpoints. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Incidence
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (color : GlobalGap d → ZMod 2)
variable (stable : ∀ (B : Band d) (e : Bool),color (nextGap (B,false) e)=color (nextGap (B,true) e))

def delta (e : Graph.Edge p) : ZMod 2 :=
  Sum.elim (rectFlux p color) (fun _ => 0) (Graph.kind p e)

private theorem chosen (a : Rect.Selected p) :
    (Graph.kind p).symm (.inl a) = ⟨a.1.1,a.2⟩ := rfl
private theorem unchosen (a : Graph.Whole p) :
    (Graph.kind p).symm (.inr a) = a.1 := rfl

include stable in
theorem rect_same_end (tree : Nat.card (Graph.Edge p)+1=Nat.card (Graph.Vertex p)) (a : Rect.Selected p) :
    sideColor color (side p (a,false))=sideColor color (side p (a,true)) := by
  classical
  letI := Fintype.ofFinite (Graph.Vertex p)
  letI := Fintype.ofFinite (Graph.Edge p)
  letI := Fintype.ofFinite (Graph.Whole p)
  letI := Fintype.ofFinite (Rect.Selected p)
  let code (v : Graph.Vertex p) (e : Graph.Edge p) :=
    (if Graph.src p e=v then delta p color e else 0)-(if Graph.dst p e=v then delta p color e else 0)
  have balance (v : Graph.Vertex p) : (∑ k,code v k)=0 := by
    rw [←Equiv.sum_comp (Graph.kind p).symm (code v),Fintype.sum_sum_type]
    have zero (w : Graph.Whole p) : code v ((Graph.kind p).symm (.inr w))=0 := by
      simp [code,delta]
    simp only [zero,Finset.sum_const_zero,add_zero]
    rcases v with r|r
    · have h := regional_flux p false color stable r
      convert h using 1
      apply Finset.sum_congr rfl
      intro k _
      have src : Graph.src p ((Graph.kind p).symm (.inl k))=Sum.inl r ↔ Graph.reg d false k.1.1=r.1 := by
        change Sum.inl (α:=Graph.Level p false) (β:=Graph.Level p true) ⟨_,_⟩=.inl r ↔ _
        simp [Subtype.ext_iff]
      simp [code,src,Graph.dst,delta]
    · have h := regional_flux p true color stable r
      convert h using 1
      apply Finset.sum_congr rfl
      intro k _
      have dst : Graph.dst p ((Graph.kind p).symm (.inl k))=Sum.inr r ↔ Graph.reg d true k.1.1=r.1 := by
        change Sum.inr (α:=Graph.Level p false) (β:=Graph.Level p true) ⟨_,_⟩=.inr r ↔ _
        simp [Subtype.ext_iff]
      simp [code,dst,Graph.src,delta,ZMod.neg_eq_self_mod_two]
  have hh := TreeFlux.tree_zero (Graph.src p) (Graph.dst p) (Graph.root p) (Graph.connected p)
    tree (delta p color) balance ((Graph.kind p).symm (.inl a))
  simp only [delta,Equiv.apply_symm_apply,Sum.elim_inl,rectFlux] at hh
  have e := eq_neg_of_add_eq_zero_left hh
  rw [ZMod.neg_eq_self_mod_two] at e
  exact e.symm

#print axioms rect_same_end
end RegularJordan.ActualSlots.HLevel
