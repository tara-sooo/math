import Mathlib.Logic.Relation

/-! Deleting unmarked flags from an actual connected boundary walk. This
works for directed or undirected steps, and detected occurrences need not be
consecutive primitive flags. Only runs between successive marks are tested.
-/
namespace CurvedJ3.RibbonMarks
variable {F I : Type*}

/-- A nonempty run with no marked *interior* flag. Its two endpoints may be
marked or unmarked. -/
inductive Run (E : F → F → Prop) (quiet : F → Prop) : F → F → Prop where
  | one {u v} (step : E u v) : Run E quiet u v
  | tail {u v w} (pre : Run E quiet u v) (h : quiet v) (step : E v w) : Run E quiet u w

/-- The transition condition is local to one actual run and allows it to
return to its starting occurrence. No global projected walk is assumed. -/
theorem compress {E : F → F → Prop} {A : I → I → Prop} (mark : F → Option I)
    (transition : ∀ {u v i j}, Run E (fun f => mark f=none) u v →
      mark u=some i → mark v=some j → i=j ∨ A i j)
    {x y : F} {i j : I} (h : Relation.ReflTransGen E x y) (hx : mark x=some i) (hy : mark y=some j) :
    Relation.ReflTransGen A i j := by
  have collect {z : F} (p : Relation.ReflTransGen E x z) :
      ∃ w k, mark w=some k ∧ Relation.ReflTransGen A i k ∧
        (w=z ∨ (Run E (fun f => mark f=none) w z ∧ mark z=none)) := by
    induction p with
    | refl => exact ⟨x,i,hx,.refl,Or.inl rfl⟩
    | @tail u v _ step ih =>
      obtain ⟨w,k,hw,pa,rest⟩ := ih
      have seg : Run E (fun f => mark f=none) w v := by
        rcases rest with he|⟨r,hr⟩
        · exact he ▸ Run.one step
        · exact .tail r hr step
      cases hm : mark v with
      | none => exact ⟨w,k,hw,pa,Or.inr ⟨seg,rfl⟩⟩
      | some l =>
        refine ⟨v,l,hm,?_,Or.inl rfl⟩
        rcases transition seg hw hm with he|e
        · exact he ▸ pa
        · exact .tail pa e
  obtain ⟨w,k,hw,pa,rest⟩ := collect h
  rcases rest with he|⟨_,hn⟩
  · subst w
    have he := Option.some.inj (hw.symm.trans hy)
    exact he ▸ pa
  · simp [hy] at hn

end CurvedJ3.RibbonMarks
