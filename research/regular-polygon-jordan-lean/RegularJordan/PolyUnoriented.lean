import RegularJordan.PolyStableSplit
import RegularJordan.PolyCanonical
import Schoenflies.Concatenate

/-! All rigid motions of the original, unoriented edges are respected. -/
noncomputable section
open Set CurvedDudeney CurvedDudeney.Alpha
namespace CurvedJ3.PolyReplace
variable {E : Type*} {A : E→Arc}
namespace StableSplit
theorem redraw [Finite E] (s : StableSplit A) (tag : E→Bool) (old : EmbeddedArcs A tag)
    (U W : E→Set Plane) (hU : ∀ e,IsOpen (U e)) (hW : ∀ e,IsOpen (W e))
    (hfit : ∀ e,(A e).carrier⊆U e) (hwide : ∀ e,Beta.arcOpen (A e)⊆W e) :
    ∃ B : E→Set Plane,
      (∀ e, ∃ l r : List Plane,B e=Schoenflies.poly l ∪ Schoenflies.poly r) ∧
      (∀ e,Schoenflies.IsArcBetween (B e) (A e).start (A e).finish) ∧
      (∀ e,s.mark e∈B e \ {(A e).start,(A e).finish}) ∧
      (∀ e, B e⊆U e) ∧
      (∀ e f,e≠f→tag e=tag f→∀ x∈B e,x∈B f→
        (x=(A e).start ∨ x=(A e).finish) ∧ (x=(A f).start ∨ x=(A f).finish)) ∧
      (∀ e f (g : Plane ≃ᵢ Plane),g '' (A e).carrier=(A f).carrier → g '' B e=B f) ∧
      (∀ e,(A e).IsStraight→B e=(A e).carrier) ∧
      (∀ e (H : Set Plane),Convex ℝ H→(A e).carrier⊆H→W e⊆H→B e⊆H) := by
  obtain ⟨b,hb,hcross,hm,hfreeze,hconv⟩ := redraw_marked_actual_arcs s.child (fun v => tag v.1)
    (s.child_embedded old) (fun v => U v.1) (fun v => W v.1) (fun v => hU v.1)
    (fun v => hW v.1) (fun v => (s.inside_old _ _).trans (hfit v.1))
    (fun v => (s.open_sub v).trans (hwide v.1))
  let B (e : E) := b (e,false) ∪ b (e,true)
  have toOld (u : E×Bool) (i : Bool) : oldPort (s.child u) i∈(s.child u).carrier := by
    cases i
    · exact (arc_upstream _).left_mem
    · exact (arc_upstream _).right_mem
  have oldBoth (u v : E×Bool) (hn : u≠v) (ht : tag u.1=tag v.1) {x : Plane}
      (hu : x∈b u) (hv : x∈b v) : x∈(s.child u).carrier ∧ x∈(s.child v).carrier := by
    obtain ⟨i,j,hi,hj⟩ := hcross u v hn ht x hu hv
    exact ⟨hi ▸ toOld u i,hj ▸ toOld v j⟩
  have harc (e : E) (i : Bool) :
      Schoenflies.IsArcBetween (b (e,i)) (oldPort (A e) i) (s.mark e) := by
    have q := (hb (e,i)).2.1
    rw [s.c0,s.c1] at q
    exact q
  have one (e f : E) (g : Plane ≃ᵢ Plane) (h : g '' (A e).carrier=(A f).carrier) :
      g '' B e ⊆ B f := by
    rintro _ ⟨x,hx,rfl⟩
    have p (i : Bool) (hi : x∈b (e,i)) : g x∈B f := by
      obtain ⟨j,hj,h0⟩ := s.agree e f g h i
      have hmem : g x∈b (f,j) := (hm _ _ g hj h0) ▸ mem_image_of_mem g hi
      cases j
      · exact Or.inl hmem
      · exact Or.inr hmem
    exact hx.elim (p false) (p true)
  refine ⟨B,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e
    obtain ⟨l,hl⟩ := (hb (e,false)).1
    obtain ⟨r,hr⟩ := (hb (e,true)).1
    exact ⟨l,r,congrArg₂ (· ∪ ·) hl hr⟩
  · intro e
    apply (harc e false).concatenate (harc e true).reverse
    intro x hx hy
    obtain ⟨hl,hr⟩ := oldBoth (e,false) (e,true) (by simp) rfl hx hy
    exact s.halves_meet e hl hr
  · intro e
    exact ⟨Or.inl (harc e false).right_mem,(s.interior_mark e).2⟩
  · intro e
    exact union_subset (hb (e,false)).2.2 (hb (e,true)).2.2
  · intro e f hn ht x hx hy
    have onepair (i j : Bool) (hi : x∈b (e,i)) (hj : x∈b (f,j)) :
        (x=(A e).start ∨ x=(A e).finish) ∧ (x=(A f).start ∨ x=(A f).finish) := by
      obtain ⟨h1,h2⟩ := oldBoth (e,i) (f,j) (fun eq => hn (congrArg Prod.fst eq)) ht hi hj
      exact old e f hn ht x (s.inside_old _ _ h1) (s.inside_old _ _ h2)
    rcases hx with h|h <;> rcases hy with q|q
    · exact onepair false false h q
    · exact onepair false true h q
    · exact onepair true false h q
    · exact onepair true true h q
  · intro e f g h
    apply subset_antisymm (one e f g h)
    have inv : g.symm '' (A f).carrier=(A e).carrier := by rw [←h,image_image]; simp
    intro x hx
    have w := one f e g.symm inv (mem_image_of_mem _ hx)
    exact ⟨g.symm x,w,g.apply_symm_apply x⟩
  · intro e he
    have straight (i : Bool) : (s.child (e,i)).IsStraight := by
      have hc : Convex ℝ (A e).carrier := by rw [he]; exact convex_segment _ _
      have ha := arc_upstream (s.child (e,i))
      exact ha.eq_of_subset_arc (Schoenflies.isArcBetween_segment (arc_start_ne_finish _))
        (arc_upstream (A e)) (s.inside_old _ _) (hc.segment_subset
          (s.inside_old _ _ ha.left_mem) (s.inside_old _ _ ha.right_mem))
    change b (e,false) ∪ b (e,true)=_
    rw [hfreeze _ (straight false),hfreeze _ (straight true),s.cover]
  · intro e H hc ho hw
    exact union_subset (hconv (e,false) H hc ((s.inside_old _ _).trans ho) hw)
      (hconv (e,true) H hc ((s.inside_old _ _).trans ho) hw)
end StableSplit
end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.StableSplit.redraw
