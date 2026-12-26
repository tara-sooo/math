import RegularJordan.PolyFromSeams
import RegularJordan.PolySoftMatch

/-! Whole-edge synchronization is needed only on the live residual;
the old images of arbitrary subdivision vertices on straight sets are irrelevant. -/
noncomputable section
open Set CurvedDudeney CurvedDudeney.Alpha
namespace CurvedJ3.PolyReplace
variable {I E : Type*} {H : Bool→Set Plane} {P : Bool→I→Set Plane} {A : E→Arc} {tag : E→Bool}
abbrev Owned (d : FiniteSeams H P A tag) (t : Bool) (i : I) := {e : E // tag e=t ∧ d.own i e}
abbrev LiveEdge (d : FiniteSeams H P A tag) (live : E→Prop) (t : Bool) (i : I) :=
  {e : Owned d t i // live e.val}

def MatchesLive (d : FiniteSeams H P A tag) (g : I→Plane ≃ᵢ Plane) (live : E→Prop) : Prop :=
  ∀ i, (∀ e : LiveEdge d live false i,∃ f : LiveEdge d live true i,
    g i '' (A e.val.val).carrier=(A f.val.val).carrier) ∧
    (∀ f : LiveEdge d live true i,∃ e : LiveEdge d live false i,
    g i '' (A e.val.val).carrier=(A f.val.val).carrier)

theorem FiniteSeams.polygonalize_live [Finite I] [Nonempty I] [Finite E]
    (d : FiniteSeams H P A tag) (g : I→Plane ≃ᵢ Plane) (live : E→Prop)
    (hs : ∀ e,¬live e→(A e).IsStraight) (hm : MatchesLive d g live)
    (hP : ∀ i,g i '' P false i=P true i) (hH : ∀ t,IsJordanPiece (H t))
    (hconv : ∀ t,Convex ℝ (H t)) (hp : ∀ t i,IsJordanPiece (P t i))
    (hc : ∀ t,(⋃ i,P t i)=H t)
    (hd : ∀ t,Pairwise fun i j => Disjoint (interior (P t i)) (interior (P t j))) :
    ∃ Q : I→Set Plane,
      (∀ i, (∃ n : ℕ, ∃ a b : Fin n→Plane, frontier (Q i) ⊆ ⋃ k, segment ℝ (a k) (b k)) ∧
        IsPreconnected (interior (Q i))) ∧
      (⋃ i,Q i)=H false ∧ (⋃ i,g i '' Q i)=H true ∧
      Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))) ∧
      Pairwise (fun i j => Disjoint (interior (g i '' Q i)) (interior (g j '' Q j))) := by
  obtain ⟨b⟩ := d.guarded_redraw hH hconv hp hc hd
  let union (F : E→Set Plane) (t : Bool) (i : I) := ⋃ e : LiveEdge d live t i,F e.val.val
  let old (e : E) := (A e).carrier
  have residual (t : Bool) (i : I) :
      ownerCycle d.own tag b.edge t i=(frontier (P t i) \ union old t i) ∪ union b.edge t i := by
    rw [d.exactRim]
    apply redraw_union_residual (fun e : Owned d t i => old e.val) (fun e => b.edge e.val)
      (fun e => live e.val) (fun e h => b.freeze e.val (hs _ h))
    rintro e f he hf x ⟨hx,hy⟩
    have hn : e.val≠f.val := fun q => he (q.symm ▸ hf)
    have ht := d.embedded _ _ hn (e.property.1.trans f.property.1.symm) x hx hy
    rcases ht.2 with h|h
    · exact h ▸ (b.arc f.val).left_mem
    · exact h ▸ (b.arc f.val).right_mem
  apply exact_two_tag_weak_output (b.verify_host hH hconv hp hd false)
    (b.verify_host hH hconv hp hd true) g
  intro i
  have oldMove : g i '' union old false i=union old true i :=
    matched_union _ _ _ (hm i).1 (hm i).2
  have newMove : g i '' union b.edge false i=union b.edge true i := by
    apply matched_union
    · intro e
      obtain ⟨f,h⟩ := (hm i).1 e
      exact ⟨f,b.motion _ _ _ h⟩
    · intro f
      obtain ⟨e,h⟩ := (hm i).2 f
      exact ⟨e,b.motion _ _ _ h⟩
  have hfront : g i '' frontier (P false i)=frontier (P true i) := by
    change (g i).toHomeomorph '' frontier (P false i)=_
    rw [(g i).toHomeomorph.image_frontier]
    exact congrArg frontier (hP i)
  rw [residual,residual,image_union,image_sdiff (g i).injective,hfront,oldMove,newMove]

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.FiniteSeams.polygonalize_live
