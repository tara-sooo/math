import RegularJordan.PolyOneHost
import Schoenflies.PolyPath

/-!
# Exact two-tag output matching the polygonal lower bound's weak interface

A global finite family of primitive segments suffices for the frontier
cover of *each* owner: there is no need to number the edges in cyclic
order, or to give the upstream development our rotation system. This
uses the literal `Fin m` formulation and keeps the original isometries.
-/
noncomputable section
open Set CurvedDudeney CurvedDudeney.Alpha
namespace CurvedJ3.PolyReplace

def FiniteSegments (S : Set Plane) : Prop :=
  ∃ n : ℕ, ∃ a b : Fin n → Plane, S ⊆ ⋃ k, segment ℝ (a k) (b k)

theorem finiteSegments_of_family {T : Type*} [Finite T] (a b : T→Plane) {S : Set Plane}
    (h : S ⊆ ⋃ t, segment ℝ (a t) (b t)) : FiniteSegments S := by
  classical
  letI := Fintype.ofFinite T
  let e := Fintype.equivFin T
  refine ⟨Fintype.card T,fun k => a (e.symm k),fun k => b (e.symm k),?_⟩
  intro x hx
  obtain ⟨t,ht⟩ := mem_iUnion.mp (h hx)
  exact mem_iUnion.mpr ⟨e t,by simpa using ht⟩

/-- Chosen edges can be assembled using any finite family of polylines.
The supporting segments are produced by recursion on actual vertex lists,
including the (immaterial) degenerate singleton case. -/
def polyPairs : List Plane → List (Plane × Plane)
  | [] => []
  | [x] => [(x,x)]
  | x::y::ys => (x,y)::polyPairs (y::ys)

theorem polyPairs_cover : ∀ l : List Plane, ∀ x∈Schoenflies.poly l,
    ∃ p ∈ polyPairs l, x ∈ segment ℝ p.1 p.2
  | [],_,h => by simp at h
  | [a],x,h => by
    have hx : x=a := h
    exact ⟨(a,a),by simp [polyPairs],hx ▸ left_mem_segment ℝ a a⟩
  | a::b::l,x,h => by
    rw [Schoenflies.poly_cons_cons] at h
    rcases h with hs|ht
    · exact ⟨(a,b),by simp [polyPairs],hs⟩
    · obtain ⟨p,hp,hsp⟩ := polyPairs_cover (b::l) x ht
      exact ⟨p,List.mem_cons_of_mem _ hp,hsp⟩

theorem finiteSegments_of_polylines {E : Type*} [Finite E] (l : E→List Plane) {S : Set Plane}
    (h : S ⊆ ⋃ e, Schoenflies.poly (l e)) : FiniteSegments S := by
  let Q := ⋃ e, {p : Plane×Plane | p∈polyPairs (l e)}
  have hQ : Q.Finite := finite_iUnion fun e => (polyPairs (l e)).finite_toSet
  letI : Finite Q := hQ
  apply finiteSegments_of_family (fun q : Q => q.val.1) (fun q : Q => q.val.2)
  intro x hx
  obtain ⟨e,he⟩ := mem_iUnion.mp (h hx)
  obtain ⟨p,hp,hsp⟩ := polyPairs_cover (l e) x he
  exact mem_iUnion.mpr ⟨⟨p,mem_iUnion.mpr ⟨e,hp⟩⟩,hsp⟩

/-- Bundle only the already proved **outputs** of one host. The inputs
are produced by the undirected drawing argument and the finite polygonal
edge lists; these fields are not added to the curved-dissection target. -/
structure VerifiedHost {I : Type*} (H : Set Plane) (C : I→Set Plane) : Prop where
  jordan : ∀ i, IsJordanCurve (C i)
  cover : (⋃ i, filled (C i))=H
  disjoint : Pairwise fun i j => Disjoint (interior (filled (C i))) (interior (filled (C j)))
  segments : ∀ i, FiniteSegments (C i)

/-- Combine the two actual host conclusions with literal matches of the
boundary sets. The same given independent rigid motions act on the exact
closed disks; no new, differently chosen motions appear in the second tag. -/
theorem exact_two_tag_weak_output {I : Type*} {H K : Set Plane} {A B : I→Set Plane}
    (ha : VerifiedHost H A) (hb : VerifiedHost K B) (g : I→Plane ≃ᵢ Plane)
    (hm : ∀ i, g i '' A i=B i) :
    ∃ P : I→Set Plane,
      (∀ i, (∃ n : ℕ, ∃ a b : Fin n→Plane, frontier (P i) ⊆ ⋃ k, segment ℝ (a k) (b k)) ∧
        IsPreconnected (interior (P i))) ∧
      (⋃ i, P i)=H ∧ (⋃ i, g i '' P i)=K ∧
      Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) ∧
      Pairwise (fun i j => Disjoint (interior (g i '' P i)) (interior (g j '' P j))) := by
  have hmap (i : I) := filled_transport (g i) (hm i)
  refine ⟨fun i => filled (A i),?_,ha.cover,?_,ha.disjoint,?_⟩
  · intro i
    refine ⟨?_,(jordanPieceTopology _ (filled_jordan (ha.jordan i))).2.2.1.isPreconnected⟩
    rw [filled_frontier (ha.jordan i)]
    exact ha.segments i
  · simpa only [hmap] using hb.cover
  · intro i j hij
    change Disjoint (interior (g i '' filled (A i))) (interior (g j '' filled (A j)))
    rw [hmap,hmap]; exact hb.disjoint hij

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.finiteSegments_of_polylines
#print axioms CurvedJ3.PolyReplace.exact_two_tag_weak_output
