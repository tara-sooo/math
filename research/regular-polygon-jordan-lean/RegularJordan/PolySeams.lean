import RegularJordan.PolyOwnerCycle
import RegularJordan.PolyLocalHost
import RegularJordan.PolyGuardAssignment
import RegularJordan.PolyCanonical

/-!
# The actual finite physical-edge interface and owner-incidence transfer

The interface names only the original two geometric subdivisions: ordinary
arc endpoints and incidence on the *original* pieces, frozen rim edges,
and whole-edge matches of their actual motions. No replacement, Jordan
curve, face permutation, new interior or cover is supplied. Constructing
this finite subdivision from the low-piece dissection is the prior
finite-residual problem; it is not asserted by this file.
-/
noncomputable section
open Set CurvedDudeney CurvedDudeney.Alpha
namespace CurvedJ3.PolyReplace

section
variable {I E : Type*}

/-- The union of one owner's physical edges in the indicated tag. -/
def ownerCycle (own : I→E→Prop) (tag : E→Bool) (B : E→Set Plane) (t : Bool) (i : I) : Set Plane :=
  ⋃ e : {e : E // tag e=t ∧ own i e}, B e.val

theorem mem_ownerCycle {own : I→E→Prop} {tag : E→Bool} {B : E→Set Plane}
    {t : Bool} {i : I} {x : Plane} :
    x∈ownerCycle own tag B t i ↔ ∃ e, tag e=t ∧ own i e ∧ x∈B e := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := mem_iUnion.mp h
    exact ⟨e,e.property.1,e.property.2,he⟩
  · rintro ⟨e,ht,hi,hx⟩
    exact mem_iUnion.mpr ⟨⟨e,ht,hi⟩,hx⟩

structure FiniteSeams (H : Bool→Set Plane) (P : Bool→I→Set Plane)
    (A : E→Arc) (tag : E→Bool) where
  own : I→E→Prop
  embedded : EmbeddedArcs A tag
  owned : ∀ e, ∃ i, own i e
  exactRim : ∀ t i, frontier (P t i)=ownerCycle own tag (fun e => (A e).carrier) t i
  kind : ∀ e, ((A e).IsStraight ∧ (A e).carrier⊆frontier (H (tag e))) ∨
    ((A e).carrier \ {(A e).start,(A e).finish} ⊆ interior (H (tag e)) ∧
     ∃ i j, i≠j ∧ own i e ∧ own j e)

/-- Setwise old piece congruence refined on the *finite* old matched
subdivision. Both directions are necessary when an owner has many edges. -/
def MatchesOwnerEdges (own : I→E→Prop) (tag : E→Bool) (A : E→Arc) (g : I→Plane ≃ᵢ Plane) : Prop :=
  ∀ i, (∀ e, tag e=false → own i e → ∃ f, tag f=true ∧ own i f ∧ g i '' (A e).carrier=(A f).carrier) ∧
       (∀ f, tag f=true → own i f → ∃ e, tag e=false ∧ own i e ∧ g i '' (A e).carrier=(A f).carrier)

theorem transfer_owner_motion (own : I→E→Prop) (tag : E→Bool) (A : E→Arc) (g : I→Plane ≃ᵢ Plane)
    (h : MatchesOwnerEdges own tag A g) (B : E→Set Plane)
    (hm : ∀ e f (v : Plane ≃ᵢ Plane), v '' (A e).carrier=(A f).carrier → v '' B e=B f) :
    ∀ i, g i '' ownerCycle own tag B false i=ownerCycle own tag B true i := by
  intro i
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨e,ht,ho,he⟩ := mem_ownerCycle.mp hx
    obtain ⟨f,hu,ho',hf⟩ := (h i).1 e ht ho
    exact mem_ownerCycle.mpr ⟨f,hu,ho',hm e f (g i) hf ▸ ⟨x,he,rfl⟩⟩
  · intro y hy
    obtain ⟨f,ht,ho,hf⟩ := mem_ownerCycle.mp hy
    obtain ⟨e,hu,ho',he⟩ := (h i).2 f ht ho
    obtain ⟨x,hx,hxy⟩ := (hm e f (g i) he).symm ▸ hf
    exact ⟨x,mem_ownerCycle.mpr ⟨e,hu,ho',hx⟩,hxy⟩

/-- A real nonendpoint marker recovers an edge's complete set of
owners from the new boundary unions. This argument uses actual physical
edge intersections, not a presumed global face bijection. -/
theorem marker_in_cycle_iff (own : I→E→Prop) (tag : E→Bool) (A : E→Arc) (B : E→Set Plane)
    (mark : E→Plane)
    (hmark : ∀ e, mark e∈B e \ {(A e).start,(A e).finish})
    (hc : ∀ e f, e≠f → tag e=tag f → ∀ x∈B e,x∈B f →
      (x=(A e).start ∨ x=(A e).finish) ∧ (x=(A f).start ∨ x=(A f).finish)) (e : E) (i : I) :
    mark e∈ownerCycle own tag B (tag e) i ↔ own i e := by
  constructor
  · intro h
    obtain ⟨f,ht,ho,hf⟩ := mem_ownerCycle.mp h
    by_cases he : e=f
    · exact he.symm ▸ ho
    · exact ((hmark e).2 (hc e f he ht.symm _ (hmark e).1 hf).1).elim
  · intro h; exact mem_ownerCycle.mpr ⟨e,rfl,h,(hmark e).1⟩

/-- Old disjoint, nondegenerate Jordan pieces cannot have identical
boundary sets, even for positive-area Jordan curves. -/
theorem distinct_old_rims (P : I→Set Plane) (hp : ∀ i, IsJordanPiece (P i))
    (hd : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))) :
    Pairwise fun i j => frontier (P i) ≠ frontier (P j) := by
  have fill (i : I) : filled (frontier (P i))=P i := by
    obtain ⟨C,hC,hP⟩ := hp i
    have he : P i=filled C := hP
    rw [he,filled_frontier hC]
  intro i j hij he
  have hp' : P i=P j := (fill i).symm.trans ((congrArg filled he).trans (fill j))
  obtain ⟨x,hx⟩ := (jordanPieceTopology _ (hp i)).2.1
  exact Set.disjoint_left.mp (hd hij) hx (hp' ▸ hx)

variable {H : Bool→Set Plane} {P : Bool→I→Set Plane} {A : E→Arc} {tag : E→Bool}

theorem FiniteSeams.new_cycles_distinct (d : FiniteSeams H P A tag)
    (B : E→Set Plane) (mark : E→Plane)
    (hm : ∀ e i, mark e∈ownerCycle d.own tag B (tag e) i ↔ d.own i e)
    (ht : Bool) (hr : Pairwise fun i j => frontier (P ht i) ≠ frontier (P ht j)) :
    Pairwise fun i j => ownerCycle d.own tag B ht i ≠ ownerCycle d.own tag B ht j := by
  have one (i j : I) (h : ownerCycle d.own tag B ht i ⊆ ownerCycle d.own tag B ht j) :
      frontier (P ht i) ⊆ frontier (P ht j) := by
    rw [d.exactRim,d.exactRim]
    intro x hx
    obtain ⟨e,he,ho,hx'⟩ := mem_ownerCycle.mp hx
    have hmi : mark e∈ownerCycle d.own tag B ht i := he ▸ (hm e i).mpr ho
    have hmj : d.own j e := (hm e j).mp (he.symm ▸ h hmi)
    exact mem_ownerCycle.mpr ⟨e,he,hmj,hx'⟩
  intro i j hij he
  exact hr hij (Subset.antisymm (one i j he.subset) (one j i he.symm.subset))

theorem FiniteSeams.new_cycles_jordan [Finite E] (d : FiniteSeams H P A tag)
    (B : E→Set Plane) (hb : ∀ e, Schoenflies.IsArcBetween (B e) (A e).start (A e).finish)
    (cross : ∀ e f, e≠f → tag e=tag f → ∀ x∈B e,x∈B f →
      (x=(A e).start ∨ x=(A e).finish) ∧ (x=(A f).start ∨ x=(A f).finish))
    (hp : ∀ t i, IsJordanPiece (P t i)) (t : Bool) (i : I) :
    IsJordanCurve (ownerCycle d.own tag B t i) := by
  let F := {e : E // tag e=t ∧ d.own i e}
  apply redraw_actual_jordan_cycle (fun e : F => A e) (fun e => B e)
  · change IsJordanCurve (ownerCycle d.own tag (fun e => (A e).carrier) t i)
    rw [← d.exactRim]
    exact (jordanPieceTopology _ (hp _ _)).2.2.2.2
  · exact fun e => hb e
  · intro e f hn
    exact d.embedded e f (fun he => hn (Subtype.ext he)) (e.property.1.trans f.property.1.symm)
  · intro e f hn
    exact cross e f (fun he => hn (Subtype.ext he)) (e.property.1.trans f.property.1.symm)

end
end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.FiniteSeams.new_cycles_jordan
#print axioms CurvedJ3.PolyReplace.FiniteSeams.new_cycles_distinct
#print axioms CurvedJ3.PolyReplace.transfer_owner_motion
