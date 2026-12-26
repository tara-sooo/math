import RegularJordan.PolyOwnerCycle
import Schoenflies.AccessibleJoin

/-! A physical old-to-new traversal is literally the identity on retained
whole arcs, not only setwise. A finite connected union of polygonal
chains has one chain presentation, allowing raw_face_side to apply. -/
noncomputable section
open Set Function CurvedDudeney CurvedDudeney.Alpha CurvedDudeney.Gamma
namespace CurvedJ3.PolyReplace

theorem homeo_fixing_full_edges {E : Type*} [Finite E] (A : E→Arc) (B : E→Set Plane)
    (fixed : E→Prop) (hf : ∀ e,fixed e→B e=(A e).carrier)
    (ha : ∀ e,Schoenflies.IsArcBetween (B e) (A e).start (A e).finish)
    (oldx : ∀ e f,e≠f→∀ x∈(A e).carrier,x∈(A f).carrier→
      (x=(A e).start ∨ x=(A e).finish) ∧ (x=(A f).start ∨ x=(A f).finish))
    (newx : ∀ e f,e≠f→∀ x∈B e,x∈B f→
      (x=(A e).start ∨ x=(A e).finish) ∧ (x=(A f).start ∨ x=(A f).finish)) :
    ∃ h : ↥(⋃ e,(A e).carrier) ≃ₜ ↥(⋃ e,B e),
      ∀ e, fixed e → ∀ x∈(A e).carrier, ∀ hx : x∈⋃ k,(A k).carrier,
      (h ⟨x,hx⟩).val=x := by
  classical
  choose b hb h0 h1 using fun e => arc_of_upstream (ha e)
  let c (e : E) := if fixed e then A e else b e
  have hc (e : E) : (c e).carrier=B e ∧ (c e).start=(A e).start ∧ (c e).finish=(A e).finish := by
    by_cases he : fixed e
    · simpa only [c,if_pos he,hf e he] using
        (show (A e).carrier=(A e).carrier ∧ (A e).start=(A e).start ∧ (A e).finish=(A e).finish from
          ⟨rfl,rfl,rfl⟩)
    · simpa only [c,if_neg he] using (show (b e).carrier=B e ∧ (b e).start=(A e).start ∧
        (b e).finish=(A e).finish from ⟨hb e,h0 e,h1 e⟩)
  have xc : ∀ e f,e≠f→∀ x∈(c e).carrier,x∈(c f).carrier→
      (x=(c e).start ∨ x=(c e).finish) ∧ (x=(c f).start ∨ x=(c f).finish) := by
    simpa only [fun e => (hc e).1,fun e => (hc e).2.1,fun e => (hc e).2.2] using newx
  obtain ⟨g,hg⟩ := finite_redrawing_homeo (fun e => (A e).point) (fun e => (c e).point)
    (⊥ : ArcParam) ⊤ (fun e => (A e).continuous) (fun e => (c e).continuous)
    (fun e => (A e).injective) (fun e => (c e).injective)
    (fun e => (hc e).2.1.symm) (fun e => (hc e).2.2.symm)
    (arc_graph_tips A oldx) (arc_graph_tips c xc)
  have hc' : (⋃ e,B e)=range (uncurry (fun e => (c e).point)) := by
    simpa only [fun e => (hc e).1] using union_arc_ranges c
  let h := (Homeomorph.setCongr (union_arc_ranges A)).trans (g.trans (Homeomorph.setCongr hc'.symm))
  refine ⟨h,?_⟩
  rintro e he _ ⟨t,rfl⟩ hx
  change (g ⟨(A e).point t,_⟩).val=(A e).point t
  exact (hg e t).trans (by simp only [c,if_pos he])

open Schoenflies in
theorem polygonal_of_connected_finite_union {E : Type*} [Finite E] (B : E→Set CurvedDudeney.Plane)
    (hp : ∀ e,IsPolygonal (B e)) (hn : ∀ e,(B e).Nonempty)
    (hconn : IsConnected (⋃ e,B e)) : IsPolygonal (⋃ e,B e) := by
  classical
  letI := Fintype.ofFinite E
  obtain ⟨x,hx⟩ := hconn.nonempty
  have expand (e : E) : ∃ A : Set CurvedDudeney.Plane, IsPolygonal A ∧ B e⊆A ∧ A⊆⋃ j,B j ∧ x∈A := by
    obtain ⟨y,hy⟩ := hn e
    by_cases he : x=y
    · exact ⟨B e,hp e,subset_rfl,subset_iUnion _ e,he ▸ hy⟩
    have union : (⋃ j∈(univ : Set E),B j)=⋃ j,B j := by simp
    obtain ⟨q,qsub,pq,aq⟩ := exists_simple_arc_of_biUnion_finite (A := B)
      (finite_univ : (univ : Set E).Finite) (fun i _ => hp i) (union.symm ▸ hconn.isPreconnected) he
      (union.ge hx) (union.ge (mem_iUnion.mpr ⟨e,hy⟩))
    exact ⟨q ∪ B e,pq.union (hp e) ⟨y,aq.right_mem,hy⟩,subset_union_right,
      union_subset (qsub.trans union.le) (subset_iUnion _ e),Or.inl aq.left_mem⟩
  choose C pc inc sub mem using expand
  let S : Finset E → Set CurvedDudeney.Plane := fun s => {x} ∪ ⋃ e∈(s : Set E), C e
  have star (s : Finset E) : IsPolygonal (S s) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[x],by simp [S]⟩
    | @insert a s _ ih =>
      have hh : S (insert a s)=S s ∪ C a := by
        ext y; simp [S,or_left_comm,or_comm]
      rw [hh]
      exact ih.union (pc a) ⟨x,Or.inl rfl,mem a⟩
  have all : S Finset.univ=⋃ e,B e := by
    ext y
    constructor
    · rintro (hy|hy)
      · exact hy ▸ hx
      · obtain ⟨e,he⟩ := mem_iUnion.mp hy
        obtain ⟨_,he⟩ := mem_iUnion.mp he
        exact sub e he
    · intro hy
      obtain ⟨e,he⟩ := mem_iUnion.mp hy
      exact Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨Finset.mem_univ _,inc e he⟩⟩)
  exact all ▸ star _
end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.homeo_fixing_full_edges
#print axioms CurvedJ3.PolyReplace.polygonal_of_connected_finite_union
