import RegularJordan.ActualHorizontalDegree
import RegularJordan.PhysicalEuler
/-! Counting the surviving edges of the *same* finite geometric mesh.
A noncut vertex keeps all incidences; at a trim vertex of degree two we
exhibit a kept and a deleted branch, and hence exactly one surviving end. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.Horizontal
open Set CurvedDudeney
open scoped Classical
variable {E V : Type*} {S M H : Set Plane}

abbrev Kept (G : Mesh S M E) (H : Set Plane) := {e : E // (G.edge e).carrier⊆H}
def submesh (G : Mesh S M E) (tile : Tiled G H) : Mesh H M (Kept G H) where
  edge := fun e => G.edge e.1
  sub := fun e => e.2
  cover := fun x hx => by obtain ⟨e,hx,he⟩ := tile x hx; exact ⟨⟨e,he⟩,hx⟩
  sep := fun e f ne => G.sep _ _ (fun h => ne (Subtype.ext h))
  free := fun e => G.free e.1
  ends := fun e => G.ends e.1

theorem mass_sub [Fintype E] (G : Mesh S M E) (tile : Tiled G H) (x : Plane) :
    mass (submesh G tile) x = (Finset.univ.filter (fun e : E => x∈(G.edge e).carrier ∧ (G.edge e).carrier⊆H)).card := by
  classical
  let J := Finset.univ.filter (fun e : Kept G H => x∈(G.edge e.val).carrier)
  let v : Kept G H ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : J.map v=Finset.univ.filter (fun e : E => x∈(G.edge e).carrier ∧ (G.edge e).carrier⊆H) := by
    ext e
    simp only [J,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨ht,t.2⟩
    · rintro ⟨he,hs⟩
      exact ⟨⟨e,hs⟩,he,rfl⟩
  change J.card=_
  rw [← eq,Finset.card_map]

theorem mass_all [Fintype E] (G : Mesh S M E) (tile : Tiled G H) {x : Plane}
    (keep : ∀ e, x∈(G.edge e).carrier → (G.edge e).carrier⊆H) :
    mass (submesh G tile) x=mass G x := by
  rw [mass_sub,mass]
  congr 1
  ext e; simp only [Finset.mem_filter,Finset.mem_univ,true_and,and_iff_left_iff_imp]
  exact keep e

theorem mass_leaf [Fintype E] (G : Mesh S M E) (tile : Tiled G H) {x : Plane}
    (full : mass G x=2)
    (both : (∃ e,x∈(G.edge e).carrier ∧ (G.edge e).carrier⊆H) ∧
            (∃ f,x∈(G.edge f).carrier ∧ ¬(G.edge f).carrier⊆H)) :
    mass (submesh G tile) x=1 := by
  classical
  rw [mass_sub]
  let A := Finset.univ.filter (fun e : E => x∈(G.edge e).carrier)
  let B := Finset.univ.filter (fun e : E => x∈(G.edge e).carrier ∧ (G.edge e).carrier⊆H)
  obtain ⟨⟨i,ii,ic⟩,⟨j,ji,jc⟩⟩ := both
  have sub : B⊆A := by intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.1⟩
  have lt : B⊂A := Finset.ssubset_iff_subset_ne.mpr ⟨sub,by
    intro eq
    have member : j∈B := eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,ji⟩
    exact jc (Finset.mem_filter.mp member).2.2⟩
  have small := Finset.card_lt_card lt
  have pos : 0<B.card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ii,ic⟩⟩
  change A.card=2 at full
  change B.card=1
  omega

/-- Count the two named real endpoint maps by the exact pointwise mass.
A closed Jordan arc is not a loop. The result is valid for an arbitrary
faithful labelling of the vertices, in particular the actual old/inner/rim
disjoint sum of the Euler ledger. -/
theorem endpoint_degree [Fintype E] [DecidableEq V] (G : Mesh S M E)
    (pos : V → Plane) (inj : Function.Injective pos) (s t : E → V)
    (sl : ∀ e,pos (s e)=(G.edge e).start) (tr : ∀ e,pos (t e)=(G.edge e).finish)
    (v : V) (hm : pos v∈M) :
    PhysicalEuler.degree s t v = (mass G (pos v) : ℤ) := by
  rw [PhysicalEuler.degree,mass,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  have l : s e=v ↔ (G.edge e).start=pos v := by rw [← sl,inj.eq_iff]
  have r : t e=v ↔ (G.edge e).finish=pos v := by rw [← tr,inj.eq_iff]
  have mem : pos v∈(G.edge e).carrier ↔ (G.edge e).start=pos v ∨ (G.edge e).finish=pos v :=
    ⟨fun h => (G.at_mark e h hm).imp Eq.symm Eq.symm,fun h => h.elim
      (fun h => h ▸ Alpha.arc_start_mem _) (fun h => h ▸ Alpha.arc_finish_mem _)⟩
  simp only [l,r,mem]
  by_cases left : (G.edge e).start=pos v
  · have right : (G.edge e).finish≠pos v := fun h => Alpha.arc_start_ne_finish _ (left.trans h.symm)
    simp [left,right]
  · by_cases right : (G.edge e).finish=pos v <;> simp [left,right]

#print axioms endpoint_degree
#print axioms mass_leaf
end RegularJordan.Horizontal
