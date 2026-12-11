import CurvedDudeney.Alpha.FlagCycle

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Alpha

/-- If both flags of a face connect to the same other face, those two
faces exhaust the connected link. This accounts for parallel edges
before passing from flags to faces. -/
theorem ActualFlagLink.same_neighbor_faces_only_two {D : Three} {c : Placement} {x : Plane}
    (L : ActualFlagLink D c x)
    (connected : ∀ a b : FaceFlag D c x, Relation.ReflTransGen L.step a b)
    (f g : IncidentFace D c x)
    (hf : (L.partner (f, false)).1 = g)
    (ht : (L.partner (f, true)).1 = g) :
    ∀ k : IncidentFace D c x, k = f ∨ k = g := by
  have hflags : (L.partner (f, false)).2 ≠ (L.partner (f, true)).2 := by
    intro he
    have h : L.partner (f, false) = L.partner (f, true) :=
      Prod.ext (hf.trans ht.symm) he
    have h' := congrArg Prod.snd (L.involutive.injective h)
    cases h'
  have hbool (b : Bool) :
      b = (L.partner (f, false)).2 ∨ b = (L.partner (f, true)).2 := by
    cases b <;> cases h₀ : (L.partner (f, false)).2 <;>
      cases h₁ : (L.partner (f, true)).2 <;> simp_all
  have hstep {a b : FaceFlag D c x} (ha : a.1 = f ∨ a.1 = g) (hab : L.step a b) :
      b.1 = f ∨ b.1 = g := by
    rcases hab with rfl | rfl
    · exact ha
    · obtain ⟨i, bit⟩ := a
      rcases ha with h | h
      · change i = f at h
        subst i
        right
        cases bit
        · exact hf
        · exact ht
      · change i = g at h
        subst i
        left
        rcases hbool bit with h₀ | h₁
        · have he : (g, bit) = L.partner (f, false) := Prod.ext hf.symm h₀
          rw [he, L.involutive]
        · have he : (g, bit) = L.partner (f, true) := Prod.ext ht.symm h₁
          rw [he, L.involutive]
  have reach (b : FaceFlag D c x) (h : Relation.ReflTransGen L.step (f, false) b) :
      b.1 = f ∨ b.1 = g := by
    induction h with
    | refl => exact Or.inl rfl
    | tail _ step ih => exact hstep ih step
  intro k
  exact reach (k, false) (connected (f, false) (k, false))

end CurvedDudeney.Alpha
