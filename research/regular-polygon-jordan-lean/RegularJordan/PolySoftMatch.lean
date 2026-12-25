import Mathlib.Data.Set.Lattice.Image

/-!
# Unsynchronized subdivisions inside the already frozen straight sets

Whole-edge matches are required only for **live** edges. Frozen
subdivision vertices need not be transported. This matters in the
presence of nontrivial (for example irrational translation) dynamics
on a retained straight portion.
-/
open Set
namespace CurvedJ3.PolyReplace

/-- When a frozen edge meets an old live edge, their meeting point is
retained on that same new live edge. The resulting elementary identity
makes the forgotten straight subdivisions harmless. -/
theorem redraw_union_residual {X E : Type*} (A B : E→Set X) (live : E→Prop)
    (hf : ∀ e, ¬live e → B e=A e)
    (hm : ∀ e f, ¬live e → live f → A e ∩ A f ⊆ B f) :
    (⋃ e,B e) =
      ((⋃ e,A e) \ ⋃ e : {e // live e}, A e.val) ∪ ⋃ e : {e // live e}, B e.val := by
  ext x
  constructor
  · intro h
    obtain ⟨e,he⟩ := mem_iUnion.mp h
    by_cases hl : live e
    · exact Or.inr (mem_iUnion.mpr ⟨⟨e,hl⟩,he⟩)
    · have hA := (hf e hl) ▸ he
      by_cases hv : x∈⋃ e : {e // live e}, A e.val
      · obtain ⟨f,hf'⟩ := mem_iUnion.mp hv
        exact Or.inr (mem_iUnion.mpr ⟨f,hm e f.val hl f.property ⟨hA,hf'⟩⟩)
      · exact Or.inl ⟨mem_iUnion.mpr ⟨e,hA⟩,hv⟩
  · rintro (⟨ho,hout⟩|hn)
    · obtain ⟨e,he⟩ := mem_iUnion.mp ho
      have hf' : ¬live e := fun hl => hout (mem_iUnion.mpr ⟨⟨e,hl⟩,he⟩)
      exact mem_iUnion.mpr ⟨e,(hf e hf').symm ▸ he⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hn
      exact mem_iUnion.mpr ⟨e.val,he⟩

theorem matched_union {X Y E F : Type*} (A : E→Set X) (B : F→Set Y)
    (g : X→Y) (h1 : ∀ e,∃ f,g '' A e=B f) (h2 : ∀ f,∃ e,g '' A e=B f) :
    g '' (⋃ e,A e)=⋃ f,B f := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨e,he⟩ := mem_iUnion.mp hx
    obtain ⟨f,hf⟩ := h1 e
    exact mem_iUnion.mpr ⟨f,hf ▸ mem_image_of_mem g he⟩
  · intro y hy
    obtain ⟨f,hf⟩ := mem_iUnion.mp hy
    obtain ⟨e,he⟩ := h2 f
    obtain ⟨x,hx,heq⟩ := he.symm ▸ hf
    exact ⟨x,mem_iUnion.mpr ⟨e,hx⟩,heq⟩

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.redraw_union_residual
