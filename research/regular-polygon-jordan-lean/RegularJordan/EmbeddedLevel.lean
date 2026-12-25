import RegularJordan.ClosedIncidence
import RegularJordan.HorizontalRank
import Mathlib.Data.Finite.Sum

/-! A horizontal finite physical graph is a genuine graph of carrier
sets, not an unrelated abstract incidence witness. Intersections at
equal-coordinate vertices give walks, and conversely real horizontal
connectedness of an owner slot gives equality of component labels. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.EmbeddedLevel
open Set Incidence ClosedIncidence
variable {V E X : Type*} {s t : E → V}

def patch (pos : V → X) (edge : E → Set X) : V ⊕ E → Set X :=
  Sum.elim (fun v => {pos v}) edge

def anchor (s : E → V) : V ⊕ E → V := Sum.elim id s

theorem port_walk (e : E) (v : V) (h : v=s e ∨ v=t e) :
    Nonempty (Walk s t (s e) v) := by
  rcases h with rfl|rfl
  · exact ⟨.nil _⟩
  · exact ⟨.forward e (.nil _)⟩

theorem walk_of_touch (pos : V → X) (inj : Function.Injective pos) (edge : E → Set X)
    (at_vertex : ∀ v e,pos v∈edge e → v=s e ∨ v=t e)
    (touch : ∀ e f,e≠f → ∀ x∈edge e,x∈edge f → ∃ v,pos v=x)
    {i j : V ⊕ E} (hit : (patch pos edge i ∩ patch pos edge j).Nonempty) :
    Nonempty (Walk s t (anchor s i) (anchor s j)) := by
  obtain ⟨x,hx,hy⟩ := hit
  cases i with
  | inl a =>
    have ex : x=pos a := hx
    subst x
    cases j with
    | inl b =>
      have eq : a=b := inj (show pos a=pos b from hy)
      subst b
      exact ⟨.nil _⟩
    | inr f =>
      obtain ⟨p⟩ := port_walk f a (at_vertex _ _ hy)
      exact ⟨p.rev⟩
  | inr e =>
    cases j with
    | inl b =>
      have ex : x=pos b := hy
      subst x
      exact port_walk e b (at_vertex _ _ hx)
    | inr f =>
      by_cases eq : e=f
      · subst f; exact ⟨.nil _⟩
      · obtain ⟨v,rfl⟩ := touch e f eq x hx hy
        obtain ⟨p⟩ := port_walk e v (at_vertex _ _ hx)
        obtain ⟨q⟩ := port_walk f v (at_vertex _ _ hy)
        exact ⟨p.append q.rev⟩

theorem class_of_reach (pos : V → X) (inj : Function.Injective pos) (edge : E → Set X)
    (at_vertex : ∀ v e,pos v∈edge e → v=s e ∨ v=t e)
    (touch : ∀ e f,e≠f → ∀ x∈edge e,x∈edge f → ∃ v,pos v=x)
    {i j : V ⊕ E} (h : reach (patch pos edge) i j) :
    cls s t (anchor s i)=cls s t (anchor s j) := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    exact ih.trans (cls_eq.mpr (walk_of_touch pos inj edge at_vertex touch step))

theorem slot_class [TopologicalSpace X] [T1Space X] [Finite V] [Finite E]
    (pos : V → X) (inj : Function.Injective pos) (edge : E → Set X)
    (closed : ∀ e,IsClosed (edge e)) (connected : ∀ e,IsPreconnected (edge e))
    (at_vertex : ∀ v e,pos v∈edge e → v=s e ∨ v=t e)
    (touch : ∀ e f,e≠f → ∀ x∈edge e,x∈edge f → ∃ v,pos v=x)
    {S : Set X} (hs : IsPreconnected S) (sub : S⊆⋃ j,patch pos edge j)
    {u v : V} (a : pos u∈S) (b : pos v∈S) : cls s t u=cls s t v := by
  have hc : ∀ i,IsClosed (patch pos edge i) := fun i => by
    cases i with | inl v => exact isClosed_singleton | inr e => exact closed e
  have hp : ∀ i,IsPreconnected (patch pos edge i) := fun i => by
    cases i with | inl v => exact isPreconnected_singleton | inr e => exact connected e
  have h := slot_reach (patch pos edge) hc hp hs sub
    (i:=Sum.inl u) (j:=Sum.inl v) (by rfl : pos u∈patch pos edge (.inl u)) a
    (by rfl : pos v∈patch pos edge (.inl v)) b
  exact class_of_reach pos inj edge at_vertex touch h

#print axioms slot_class
end RegularJordan.EmbeddedLevel
