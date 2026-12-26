import RegularJordan.PolyOrbit

/-! Each unlabeled actual arc has two invariant old-to-new half-edges.
The common mark is chosen equivariantly for every actual ambient motion. -/
noncomputable section
open Set CurvedDudeney CurvedDudeney.Gamma CurvedDudeney.Alpha
namespace CurvedJ3.PolyReplace
variable {E : Type*}
structure StableSplit (A : E→Arc) where
  time : E→ArcParam
  bounds : ∀ e,⊥<time e ∧ time e<⊤
  moves : ∀ e f (g : Plane ≃ᵢ Plane), g '' (A e).carrier=(A f).carrier →
    g ((A e).point (time e))=(A f).point (time f)

theorem stable_split (A : E→Arc) : Nonempty (StableSplit A) := by
  obtain ⟨t,h,m⟩ := all_arc_markers A
  exact ⟨⟨t,h,m⟩⟩

namespace StableSplit
variable {A : E→Arc} (s : StableSplit A)
def mark (e : E) := (A e).point (s.time e)
def child (v : E×Bool) := half (A v.1) (s.time v.1) (s.bounds v.1).1 (s.bounds v.1).2 v.2

theorem c0 (v : E×Bool) : (s.child v).start=oldPort (A v.1) v.2 := half_start _ _ _ _ _
theorem c1 (v : E×Bool) : (s.child v).finish=s.mark v.1 := half_finish _ _ _ _ _
theorem cover (e : E) : (s.child (e,false)).carrier ∪ (s.child (e,true)).carrier=(A e).carrier :=
  half_covered _ _ _ _
theorem inside_old (e : E) (b : Bool) : (s.child (e,b)).carrier⊆(A e).carrier :=
  half_subset _ _ _ _ _
theorem interior_mark (e : E) : s.mark e∈Beta.arcOpen (A e) := by
  refine ⟨⟨_,rfl⟩,?_⟩
  rintro (he|he)
  · exact (s.bounds e).1.ne' ((A e).injective he)
  · exact (s.bounds e).2.ne ((A e).injective he)

theorem halves_meet (e : E) {x : Plane}
    (hl : x∈(s.child (e,false)).carrier) (hr : x∈(s.child (e,true)).carrier) : x=s.mark e := by
  simp only [child,half,Bool.false_eq_true,if_false,if_true,Delta.reverseArc_carrier,
    Beta.intervalSubarc_carrier] at hl hr
  obtain ⟨u,hu,rfl⟩ := hl
  obtain ⟨v,hv,hvu⟩ := hr
  have e' : v=u := (A e).injective hvu
  exact congrArg (A e).point (le_antisymm hu.2 (e' ▸ hv.1))

theorem tip_on_child (e : E) (i : Bool) {x : Plane} (hx : x∈(s.child (e,i)).carrier)
    (he : x=(A e).start ∨ x=(A e).finish) : x=(s.child (e,i)).start := by
  rw [s.c0]
  cases i with
  | false =>
    rcases he with h|h
    · exact h
    · exfalso
      simp only [child,half,Bool.false_eq_true,if_false,Beta.intervalSubarc_carrier] at hx
      obtain ⟨u,hu,hu'⟩ := hx
      have ff : u=⊤ := (A e).injective (hu'.trans h)
      exact (s.bounds e).2.not_ge (ff ▸ hu.2)
  | true =>
    rcases he with h|h
    · exfalso
      simp only [child,half,if_true,Delta.reverseArc_carrier,Beta.intervalSubarc_carrier] at hx
      obtain ⟨u,hu,hu'⟩ := hx
      have ff : u=⊥ := (A e).injective (hu'.trans h)
      exact (s.bounds e).1.not_ge (ff ▸ hu.1)
    · exact h

theorem open_sub (v : E×Bool) : Beta.arcOpen (s.child v)⊆Beta.arcOpen (A v.1) := by
  rintro x ⟨hx,hn⟩
  exact ⟨s.inside_old _ _ hx,fun h => hn (Or.inl (s.tip_on_child _ _ hx h))⟩

theorem agree (e f : E) (g : Plane ≃ᵢ Plane) (h : g '' (A e).carrier=(A f).carrier)
    (i : Bool) : ∃ j, g '' (s.child (e,i)).carrier=(s.child (f,j)).carrier ∧
    g (s.child (e,i)).start=(s.child (f,j)).start := by
  have ex : ∃ j,g (oldPort (A e) i)=oldPort (A f) j := by
    rcases arcParamMove_orders _ _ g h with ⟨_,a,b⟩|⟨_,a,b⟩
    · cases i
      · exact ⟨false,a⟩
      · exact ⟨true,b⟩
    · cases i
      · exact ⟨true,a⟩
      · exact ⟨false,b⟩
  obtain ⟨j,hj⟩ := ex
  exact ⟨j,half_moves g h (s.moves e f g h) hj,by rw [s.c0,s.c0]; exact hj⟩

theorem child_embedded {tag : E→Bool}
    (h : ∀ e f,e≠f→tag e=tag f→∀ x∈(A e).carrier,x∈(A f).carrier→
      (x=(A e).start ∨ x=(A e).finish) ∧ (x=(A f).start ∨ x=(A f).finish)) :
    ∀ (u v : E×Bool),u≠v→tag u.1=tag v.1→∀ x∈(s.child u).carrier,x∈(s.child v).carrier→
      (x=(s.child u).start ∨ x=(s.child u).finish) ∧
      (x=(s.child v).start ∨ x=(s.child v).finish) := by
  rintro ⟨e,i⟩ ⟨f,j⟩ hn ht x hx hy
  by_cases he : e=f
  · subst f
    have ne : i≠j := fun eq => hn (eq ▸ rfl)
    have hm : x=s.mark e := by
      cases i <;> cases j
      · exact (ne rfl).elim
      · exact s.halves_meet e hx hy
      · exact s.halves_meet e hy hx
      · exact (ne rfl).elim
    exact ⟨Or.inr (hm.trans (s.c1 (e,i)).symm),Or.inr (hm.trans (s.c1 (e,j)).symm)⟩
  · have hh := h e f he ht x (s.inside_old e i hx) (s.inside_old f j hy)
    exact ⟨Or.inl (s.tip_on_child e i hx hh.1),Or.inl (s.tip_on_child f j hy hh.2)⟩

end StableSplit
end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.StableSplit.child_embedded
