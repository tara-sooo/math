import Mathlib
import GeometricCells
import FiniteParity

/-! Adapted from F/ClosedStarConnectivity.lean at a5abf6b600b13fe953f15ae9bfe846c5259a7f2a
(blob 265d356f23723089c7fad64a883e3dcfcfa62822).
The local-star reachability premise is separate from global dual connectivity.
No Euler, material Jordan boundary, or generic path theorem is assumed. -/
namespace DudeneyReflections.A.Round11.Star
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


open DudeneyReflections.E.Round9

def pointStep {F E : Type*} (cell : F → Set Plane) (l r : E → F)
    (seg : E → Set Plane) (x : Plane) (a b : F) : Prop :=
  x ∈ cell a ∧ x ∈ cell b ∧
    ∃ e, x ∈ seg e ∧ ((l e = a ∧ r e = b) ∨ (r e = a ∧ l e = b))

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
    ∀ f, sel f → DualReach l r (fun e => sel (l e) ∧ sel (r e)) seed f := by
  apply closed_star_reachable U cell (DualReach l r (fun e => sel (l e) ∧ sel (r e)))
    sel (fun _ => Relation.ReflTransGen.refl) (fun _ _ _ h1 h2 => h1.trans h2)
    hclosed hconn hcover hsel hhit _ seed hseed
  intro x hx a b ha hb
  have hp := hstar x hx a b ha hb
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih =>
    obtain ⟨ha',hb',e,_,he'⟩ := he
    have hsa := hsel x hx _ ha'
    have hsb := hsel x hx _ hb'
    rcases he' with ⟨hl,hr⟩ | ⟨hr,hl⟩
    · exact (ih ha').tail ⟨e,by change sel (l e) ∧ sel (r e); rw [hl,hr]; exact ⟨hsa,hsb⟩,Or.inl ⟨hl,hr⟩⟩
    · exact (ih ha').tail ⟨e,by change sel (l e) ∧ sel (r e); rw [hl,hr]; exact ⟨hsb,hsa⟩,Or.inr ⟨hl,hr⟩⟩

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
      DualReach l r (fun e => (l e).map label = some i ∧ (r e).map label = some i)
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
      DualReach l r (fun e => (l e).map label ≠ some i ∧ (r e).map label ≠ some i) none f := by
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


/-- A local star survives refinement whenever each old incident edge is
covered by retained subedges with child incidences, and the children of
one old face are internally star-connected. The latter is discharged by
proper_split_fiber below. No global connectivity is postulated for the
new mesh. -/
theorem refinement_star_preserved {F E G H : Type*}
    (cell : F → Set Plane) (l r : E → F) (seg : E → Set Plane)
    (cell' : G → Set Plane) (l' r' : H → G) (seg' : H → Set Plane)
    (parent : G → F)
    (hparent : ∀ g, cell' g ⊆ cell (parent g))
    (hold : ∀ x : Plane, ∀ a b, x ∈ cell a → x ∈ cell b →
      Relation.ReflTransGen (pointStep cell l r seg x) a b)
    (hfiber : ∀ x : Plane, ∀ a b, parent a = parent b →
      x ∈ cell' a → x ∈ cell' b →
      Relation.ReflTransGen (pointStep cell' l' r' seg' x) a b)
    (hretain : ∀ x : Plane, ∀ a b, pointStep cell l r seg x a b →
      ∃ u v, parent u = a ∧ parent v = b ∧ pointStep cell' l' r' seg' x u v) :
    ∀ x : Plane, ∀ a b, x ∈ cell' a → x ∈ cell' b →
      Relation.ReflTransGen (pointStep cell' l' r' seg' x) a b := by
  intro x a b ha hb
  have liftPath : ∀ p q, Relation.ReflTransGen (pointStep cell l r seg x) p q →
      ∀ u v, parent u = p → parent v = q → x ∈ cell' u → x ∈ cell' v →
        Relation.ReflTransGen (pointStep cell' l' r' seg' x) u v := by
    intro p q h
    induction h with
    | refl =>
      intro u v hu hv hxu hxv
      exact hfiber x u v (hu.trans hv.symm) hxu hxv
    | tail _ hs ih =>
      intro u v hu hv hxu hxv
      obtain ⟨g,h,hg,hh,he⟩ := hretain x _ _ hs
      exact ((ih u g hu hg hxu he.1).tail he).trans
        (hfiber x h v (hh.trans hv.symm) he.2.1 hxv)
  exact liftPath (parent a) (parent b)
    (hold x _ _ (hparent a ha) (hparent b hb)) a b rfl rfl ha hb

/-- At a proper halfspace split, the two child cells meet on the
actual common line section. If that section is the chord edge, all
new faces in one old face's fiber are locally connected.
The only nontrivial fiber is precisely the two children. -/
theorem proper_split_fiber {F G H : Type*}
    (cell' : G → Set Plane) (l' r' : H → G) (seg' : H → Set Plane)
    (parent : G → F) (u v : G) (ch : H)
    (C : Set Plane) (L : Plane →L[ℝ] ℝ) (a : ℝ)
    (hu : cell' u = DudeneyReflections.E.Round10.upperCell C L a)
    (hv : cell' v = DudeneyReflections.E.Round10.lowerCell C L a)
    (hch : seg' ch = C ∩ {x | L x = a})
    (hl : l' ch = u) (hr : r' ch = v)
    (hf : ∀ g h, parent g = parent h →
      g = h ∨ (g = u ∧ h = v) ∨ (g = v ∧ h = u)) :
    ∀ x : Plane, ∀ g h, parent g = parent h →
      x ∈ cell' g → x ∈ cell' h →
      Relation.ReflTransGen (pointStep cell' l' r' seg' x) g h := by
  intro x g h heq hg hh
  rcases hf g h heq with he | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · subst h
    exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    refine ⟨hg,hh,ch,?_,Or.inl ⟨hl,hr⟩⟩
    rw [hu,DudeneyReflections.E.Round10.upperCell] at hg
    rw [hv,DudeneyReflections.E.Round10.lowerCell] at hh
    rw [hch]
    exact ⟨hg.1,le_antisymm hh.2 hg.2⟩
  · apply Relation.ReflTransGen.single
    refine ⟨hg,hh,ch,?_,Or.inr ⟨hr,hl⟩⟩
    rw [hv,DudeneyReflections.E.Round10.lowerCell] at hg
    rw [hu,DudeneyReflections.E.Round10.upperCell] at hh
    rw [hch]
    exact ⟨hg.1,le_antisymm hg.2 hh.2⟩

/-- Exact owner representatives from actual closed owner reconstruction.
The exterior representative remains none. -/
theorem owner_representatives {F I : Type*}
    (cell : F → Set Plane) (P : I → Set Plane) (label : F → I)
    (hcover : ∀ i, (⋃ f : {f // label f = i}, cell f.1) = P i)
    (hne : ∀ i, (P i).Nonempty) :
    ∃ rep : Option I → Option F,
      (∀ i, (rep i).map label = i) ∧ rep none = none := by
  classical
  have hex : ∀ i, ∃ f, label f = i := by
    intro i
    obtain ⟨x,hx⟩ := hne i
    rw [← hcover i] at hx
    obtain ⟨f,_⟩ := mem_iUnion.mp hx
    exact ⟨f.1,f.2⟩
  choose rep hrep using hex
  refine ⟨Option.map rep,?_,rfl⟩
  intro i
  cases i with
  | none => rfl
  | some i => exact congrArg some (hrep i)

#print axioms refinement_star_preserved
#print axioms proper_split_fiber
#print axioms owner_representatives
#print axioms closed_star_reachable
#print axioms selected_dual_connected
#print axioms owner_dual_connected
#print axioms complement_dual_connected
end DudeneyReflections.A.Round11.Star
