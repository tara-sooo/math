import Mathlib
import GeometricCells

/-! Adapted from F/ClosedStarConnectivity.lean at a5abf6b600b13fe953f15ae9bfe846c5259a7f2a
(blob 265d356f23723089c7fad64a883e3dcfcfa62822).
The local-star reachability premise is separate from global dual connectivity.
No Euler, material Jordan boundary, or generic path theorem is assumed. -/
namespace DudeneyReflections.A.Round11
open Set
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Connectedness of a finite closed cover's local stars forces a
single reachability class on the selected faces. R need only be reflexive
and transitive; geometric star connectivity supplies hstar. -/
theorem closed_star_reachable {X F : Type*} [TopologicalSpace X] [Fintype F]
    (U : Set X) (cell : F → Set X) (R : F → F → Prop)
    (sel : F → Prop)
    (hrefl : ∀ f, R f f) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hclosed : ∀ f, IsClosed (cell f))
    (hconn : IsPreconnected U) (hcover : U ⊆ ⋃ f, cell f)
    (hsel : ∀ x ∈ U, ∀ f, x ∈ cell f → sel f)
    (hhit : ∀ f, sel f → (U ∩ cell f).Nonempty)
    (hstar : ∀ x ∈ U, ∀ a b, x ∈ cell a → x ∈ cell b → R a b)
    (seed : F) (hseed : sel seed) :
    ∀ f, sel f → R seed f := by
  classical
  let Good := ⋃ j : {j : F // sel j ∧ R seed j}, cell j.1
  let Bad := ⋃ j : {j : F // sel j ∧ ¬ R seed j}, cell j.1
  have hG : IsClosed Good := isClosed_iUnion_of_finite (fun j => hclosed j.1)
  have hB : IsClosed Bad := isClosed_iUnion_of_finite (fun j => hclosed j.1)
  have hdis : ∀ x ∈ U, x ∈ Good → x ∉ Bad := by
    intro x hx hg hb
    obtain ⟨a,ha⟩ := mem_iUnion.mp hg
    obtain ⟨b,hb'⟩ := mem_iUnion.mp hb
    exact b.2.2 (htrans seed a.1 b.1 a.2.2 (hstar x hx a.1 b.1 ha hb'))
  have hsub : U ⊆ Badᶜ ∪ Goodᶜ := by
    intro x hx
    by_cases hg : x ∈ Good
    · exact Or.inl (hdis x hx hg)
    · exact Or.inr hg
  intro f hf
  by_contra hnr
  obtain ⟨x,hx⟩ := hhit seed hseed
  obtain ⟨y,hy⟩ := hhit f hf
  have hxG : x ∈ Good := mem_iUnion.mpr ⟨⟨seed,hseed,hrefl seed⟩,hx.2⟩
  have hyB : y ∈ Bad := mem_iUnion.mpr ⟨⟨f,hf,hnr⟩,hy.2⟩
  have hyNG : y ∉ Good := fun h => hdis y hy.1 h hyB
  obtain ⟨z,hz,hzb,hzg⟩ := hconn Badᶜ Goodᶜ hB.isOpen_compl hG.isOpen_compl hsub
    ⟨x,hx.1,hdis x hx.1 hxG⟩ ⟨y,hy.1,hyNG⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hz)
  have hs := hsel z hz i hi
  by_cases hr : R seed i
  · exact hzg (mem_iUnion.mpr ⟨⟨i,hs,hr⟩,hi⟩)
  · exact hzb (mem_iUnion.mpr ⟨⟨i,hs,hr⟩,hi⟩)


/-- Actual shared-edge adjacency, with a closed segment for each edge.
Same definitions of left/right faces (including exterior) as E's dual graph. -/
def dualStep {F E : Type*} (l r : E → F) (a b : F) : Prop :=
  ∃ e, (l e = a ∧ r e = b) ∨ (r e = a ∧ l e = b)

def pointStep {F E : Type*} (cell : F → Set Plane) (l r : E → F)
    (seg : E → Set Plane) (x : Plane) (a b : F) : Prop :=
  x ∈ cell a ∧ x ∈ cell b ∧
    ∃ e, x ∈ seg e ∧ ((l e = a ∧ r e = b) ∨ (r e = a ∧ l e = b))

def selectedStep {F E : Type*} (l r : E → F) (sel : F → Prop)
    (a b : F) : Prop :=
  sel a ∧ sel b ∧ dualStep l r a b

/-- A connected region meeting a closed conforming mesh induces connected
selected faces. Here the genuinely local geometric invariant is connectivity
of the incident faces using edges containing the point. -/
theorem selected_dual_connected {F E : Type*} [Fintype F]
    (U : Set Plane) (cell : F → Set Plane) (l r : E → F)
    (seg : E → Set Plane) (sel : F → Prop)
    (hclosed : ∀ f, IsClosed (cell f)) (hconn : IsPreconnected U)
    (hcover : U ⊆ ⋃ f, cell f)
    (hsel : ∀ x ∈ U, ∀ f, x ∈ cell f → sel f)
    (hhit : ∀ f, sel f → (U ∩ cell f).Nonempty)
    (hstar : ∀ x ∈ U, ∀ a b, x ∈ cell a → x ∈ cell b →
      Relation.ReflTransGen (pointStep cell l r seg x) a b)
    (seed : F) (hseed : sel seed) :
    ∀ f, sel f → Relation.ReflTransGen (selectedStep l r sel) seed f := by
  apply closed_star_reachable U cell (Relation.ReflTransGen (selectedStep l r sel))
    sel (fun _ => Relation.ReflTransGen.refl) (fun _ _ _ h1 h2 => h1.trans h2)
    hclosed hconn hcover hsel hhit _ seed hseed
  intro x hx a b ha hb
  have hp := hstar x hx a b ha hb
  exact hp.mono (fun _ _ h =>
    ⟨hsel x hx _ h.1, hsel x hx _ h.2.1, by
      obtain ⟨e, _, he⟩ := h.2.2
      exact ⟨e, he⟩⟩)

/-- All closed faces, with the exterior represented by none.
Only the local star connectivity is a geometric premise. The membership
and nonempty intersection hypotheses for an owner are derived here. -/
theorem owner_dual_connected {F E I : Type*} [Fintype F]
    (K : Set Plane) (P : I → Set Plane)
    (cell : Option F → Set Plane) (label : F → I)
    (l r : E → Option F) (seg : E → Set Plane) (i : I)
    (hclosed : ∀ f, IsClosed (cell f))
    (hcover : (⋃ f, cell f) = Set.univ)
    (hout : cell none = (interior K)ᶜ)
    (hsub : ∀ f, cell (some f) ⊆ P (label f))
    (hpositive : ∀ f, (interior (cell (some f))).Nonempty)
    (hP : ∀ j, closure (interior (P j)) = P j)
    (hPK : ∀ j, P j ⊆ K)
    (hdis : Pairwise (fun j h => Disjoint (interior (P j)) (interior (P h))))
    (hconn : IsPreconnected (interior (P i)))
    (hstar : ∀ x : Plane, ∀ a b, x ∈ cell a → x ∈ cell b →
      Relation.ReflTransGen (pointStep cell l r seg x) a b)
    (seed : F) (hseed : label seed = i) :
    ∀ f : F, label f = i →
      Relation.ReflTransGen (selectedStep l r (fun o => o.map label = some i))
        (some seed) (some f) := by
  have hs := selected_dual_connected (interior (P i)) cell l r seg
    (fun o => o.map label = some i) hclosed hconn
    (by rw [hcover]; exact subset_univ _) 
    (by
      intro x hx o ho
      cases o with
      | none =>
        rw [hout] at ho
        exact False.elim (ho (interior_mono (hPK i) hx))
      | some f =>
        change some (label f) = some i
        by_contra hn
        have hne : label f ≠ i := fun h => hn (congrArg some h)
        exact (Set.disjoint_left.mp
          (DudeneyReflections.E.Round10.interior_disjoint_other_closed
            (P i) (P (label f)) (hP _) (hdis (Ne.symm hne)))) hx (hsub f ho))
    (by
      intro o ho
      cases o with
      | none => simp at ho
      | some f =>
        have he : label f = i := Option.some.inj ho
        obtain ⟨x,hx⟩ := hpositive f
        have hxi := interior_mono (hsub f) hx
        rw [he] at hxi
        exact ⟨x,hxi,interior_subset hx⟩)
    (fun x _ a b ha hb => hstar x a b ha hb)
    (some seed) (by simp [hseed])
  intro f hf
  exact hs (some f) (by simp [hf])

/-- The complement of an owner has the analogous selected dual
reachability to the exterior. No polygonal path perturbation is required. -/
theorem complement_dual_connected {F E I : Type*} [Fintype F]
    (K : Set Plane) (P : I → Set Plane)
    (cell : Option F → Set Plane) (label : F → I)
    (l r : E → Option F) (seg : E → Set Plane) (i : I)
    (hclosed : ∀ f, IsClosed (cell f))
    (hcover : (⋃ f, cell f) = Set.univ)
    (hout : cell none = (interior K)ᶜ)
    (hsub : ∀ f, cell (some f) ⊆ P (label f))
    (hpositive : ∀ f, (interior (cell (some f))).Nonempty)
    (hP : ∀ j, closure (interior (P j)) = P j)
    (hPK : ∀ j, P j ⊆ K)
    (hdis : Pairwise (fun j h => Disjoint (interior (P j)) (interior (P h))))
    (hconn : IsPreconnected (P i)ᶜ)
    (houtside : Kᶜ.Nonempty)
    (hstar : ∀ x : Plane, ∀ a b, x ∈ cell a → x ∈ cell b →
      Relation.ReflTransGen (pointStep cell l r seg x) a b) :
    ∀ f : Option F, f.map label ≠ some i →
      Relation.ReflTransGen (selectedStep l r (fun o => o.map label ≠ some i)) none f := by
  apply selected_dual_connected (P i)ᶜ cell l r seg
    (fun o => o.map label ≠ some i) hclosed hconn
    (by rw [hcover]; exact subset_univ _) _ _ _ none (by simp)
  · intro x hx o ho
    cases o with
    | none => simp
    | some f =>
      intro he
      have he' : label f = i := Option.some.inj he
      have hh := hsub f ho
      rw [he'] at hh
      exact hx hh
  · intro o ho
    cases o with
    | none =>
      obtain ⟨x,hx⟩ := houtside
      refine ⟨x,fun hi => hx (hPK i hi),?_⟩
      rw [hout]
      exact fun hi => hx (interior_subset hi)
    | some f =>
      have hne : label f ≠ i := fun h => ho (congrArg some h)
      obtain ⟨x,hx⟩ := hpositive f
      have hi := interior_mono (hsub f) hx
      refine ⟨x,?_,interior_subset hx⟩
      exact fun h => Set.disjoint_left.mp
        (DudeneyReflections.E.Round10.interior_disjoint_other_closed
          (P (label f)) (P i) (hP i) (hdis hne)) hi h
  · exact fun x _ a b ha hb => hstar x a b ha hb

#print axioms closed_star_reachable
#print axioms selected_dual_connected
#print axioms owner_dual_connected
#print axioms complement_dual_connected
end DudeneyReflections.A.Round11
