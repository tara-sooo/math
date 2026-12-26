import RegularJordan.PolyUnoriented
import RegularJordan.PolySeams

/-! Allocate exterior escape guards before drawing, in both physical pictures. -/
noncomputable section
open Set CurvedDudeney CurvedDudeney.Alpha
namespace CurvedJ3.PolyReplace
variable {I E : Type*} {H : Bool→Set Plane} {P : Bool→I→Set Plane} {A : E→Arc} {tag : E→Bool}

structure GuardedEdges (d : FiniteSeams H P A tag) where
  split : StableSplit A
  edge : E→Set Plane
  poly : ∀ e,∃ l r : List Plane,edge e=Schoenflies.poly l ∪ Schoenflies.poly r
  arc : ∀ e,Schoenflies.IsArcBetween (edge e) (A e).start (A e).finish
  marker : ∀ e,split.mark e∈edge e \ {(A e).start,(A e).finish}
  cross : ∀ e f,e≠f→tag e=tag f→∀ x∈edge e,x∈edge f→
    (x=(A e).start ∨ x=(A e).finish) ∧ (x=(A f).start ∨ x=(A f).finish)
  motion : ∀ e f (g : Plane ≃ᵢ Plane),g '' (A e).carrier=(A f).carrier → g '' edge e=edge f
  freeze : ∀ e,(A e).IsStraight→edge e=(A e).carrier
  host : ∀ e,edge e⊆H (tag e)
  guard : ∀ i e,¬d.own i e → ∃ K : Set Plane, IsPreconnected K ∧ split.mark e∈K ∧
    (∃ z∈K,z∉H (tag e)) ∧ Disjoint K (ownerCycle d.own tag edge (tag e) i)

theorem FiniteSeams.guarded_redraw [Finite I] [Finite E] (d : FiniteSeams H P A tag)
    (hH : ∀ t,IsJordanPiece (H t)) (hconv : ∀ t,Convex ℝ (H t))
    (hp : ∀ t i,IsJordanPiece (P t i)) (hc : ∀ t,(⋃ i,P t i)=H t)
    (hd : ∀ t,Pairwise fun i j => Disjoint (interior (P t i)) (interior (P t j))) :
    Nonempty (GuardedEdges d) := by
  classical
  obtain ⟨s⟩ := stable_split A
  let own (i : Bool×I) (e : E) := tag e=i.1 ∧ d.own i.2 e
  let test (i : Bool×I) (e : E) := tag e=i.1 ∧ ¬d.own i.2 e
  have hpiece (t : Bool) (i : I) : P t i⊆H t := (subset_iUnion _ i).trans (hc t).le
  have ownedOld (i : Bool×I) (e : E) (ho : own i e) : (A e).carrier⊆P i.1 i.2 := by
    intro x hx
    apply (jordanPieceTopology _ (hp _ _)).1.isClosed.frontier_subset
    rw [d.exactRim]; exact mem_ownerCycle.mpr ⟨e,ho.1,ho.2,hx⟩
  have oldHost (e : E) : (A e).carrier⊆H (tag e) := by
    obtain ⟨i,hi⟩ := d.owned e
    exact (ownedOld (tag e,i) e ⟨rfl,hi⟩).trans (hpiece _ _)
  have oldMarker := marker_in_cycle_iff d.own tag A (fun e => (A e).carrier) s.mark
    s.interior_mark d.embedded
  have outside (i : Bool×I) (e : E) (ho : test i e) : s.mark e∉P i.1 i.2 := by
    obtain ⟨j,hj⟩ := d.owned e
    have hne : i.2≠j := fun q => ho.2 (q ▸ hj)
    have hh : s.mark e∈P i.1 j := ownedOld (i.1,j) e ⟨ho.1,hj⟩ (s.interior_mark e).1
    apply nonincident_marker_outside (P i.1) (hp i.1) (hd i.1) hne hh
    rw [d.exactRim,←ho.1]
    exact fun hm => ho.2 ((oldMarker e i.2).mp hm)
  choose far hfar using fun t => (jordan_exterior (hH t)).2.1.nonempty
  obtain ⟨K,U,hK,hU,havoid⟩ := allocate_escape_tubes (fun i : Bool×I => P i.1 i.2)
    (fun i => hp _ _) (fun e => (A e).carrier) own test s.mark (fun i => far i.1)
    ownedOld outside (fun i hx => hfar i.1 (hpiece _ _ hx))
  let W (e : E) : Set Plane := if (A e).IsStraight then univ else interior (H (tag e))
  have hW (e : E) : IsOpen (W e) := by
    unfold W; split <;> first | exact isOpen_univ | exact isOpen_interior
  have hw (e : E) : Beta.arcOpen (A e)⊆W e := by
    dsimp only [W]
    split_ifs with hn
    · exact subset_univ _
    · exact ((d.kind e).resolve_left (fun q => hn q.1)).1
  obtain ⟨b,bp,ba,bm,bu,bx,bt,bf,bh⟩ := s.redraw tag d.embedded U W
    (fun e => (hU e).1) hW (fun e => (hU e).2) hw
  refine ⟨⟨s,b,bp,ba,bm,bx,bt,bf,?_,?_⟩⟩
  · intro e
    by_cases hs : (A e).IsStraight
    · exact (bf e hs).le.trans (oldHost e)
    · apply bh e _ (hconv _) (oldHost e)
      simp only [W,if_neg hs]; exact interior_subset
  · intro i e hn
    let u : Bool×I := (tag e,i)
    have ht : test u e := ⟨rfl,hn⟩
    obtain ⟨_,hk,hm,hf,_⟩ := hK u e ht
    refine ⟨K u e,hk,hm,⟨far (tag e),hf,hfar _⟩,?_⟩
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨f,ht',ho,hy'⟩ := mem_ownerCycle.mp hy
    exact disjoint_left.mp (havoid u e f ht ⟨ht',ho⟩) hx (bu f hy')

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.FiniteSeams.guarded_redraw
