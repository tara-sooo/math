import RegularJordan.PolyRetainedRows
import RegularJordan.PolyResidualCut

/-! Simultaneous polygonalization from the original two partitions and the
finite residual marked sets only. The graph, arc matches, polygonal
replacement curves, new face congruences and covered disks are outputs. -/
noncomputable section
open Set CurvedDudeney CurvedDudeney.Alpha RegularPolygonJordan.Physical
namespace CurvedJ3.PolyReplace
namespace OwnerRows
variable {P : Fin 3→Set Plane} {V : Set Plane}
abbrev Occ (R : OwnerRows P V) := (i : Fin 3) × Fin (R.n i)
def carrierAt (R : OwnerRows P V) (e : Occ R) : Set Plane := (R.arc e.1 e.2).carrier
abbrev RealEdge (R : OwnerRows P V) := ↥(range R.carrierAt)
instance (R : OwnerRows P V) : Finite (RealEdge R) := finite_range R.carrierAt
def pick (R : OwnerRows P V) (e : RealEdge R) : Occ R := e.property.choose
def realArc (R : OwnerRows P V) (e : RealEdge R) : Arc := R.arc (R.pick e).1 (R.pick e).2
theorem realArc_carrier (R : OwnerRows P V) (e : RealEdge R) : (R.realArc e).carrier=e.val :=
  e.property.choose_spec
def edgeOf (R : OwnerRows P V) (i : Fin 3) (k : Fin (R.n i)) : R.RealEdge :=
  ⟨(R.arc i k).carrier,mem_range_self (⟨i,k⟩ : Occ R)⟩

theorem physical_embedded {X : Set Plane} (R : OwnerRows P V) (h : Partition X P)
    (T : TwoCuts X P) (hs : (sites T : Set Plane)⊆V) (e f : R.RealEdge)
    (hne : e≠f) (x : Plane) (hx : x∈(R.realArc e).carrier) (hy : x∈(R.realArc f).carrier) :
    (x=(R.realArc e).start ∨ x=(R.realArc e).finish) ∧
    (x=(R.realArc f).start ∨ x=(R.realArc f).finish) := by
  have he := R.physical_overlap h T hs (R.pick e).1 (R.pick f).1 (R.pick e).2 (R.pick f).2 x hx hy
  apply he.resolve_left
  intro eq
  exact hne (Subtype.ext ((R.realArc_carrier e).symm.trans (eq.trans (R.realArc_carrier f))))
end OwnerRows

theorem polygonalize_actual_finite_residual {H : Bool→Set Plane} {P : Bool→Fin 3→Set Plane}
    (h : ∀ t, Partition (H t) (P t)) (hconv : ∀ t, Convex ℝ (H t))
    (T : ∀ t, TwoCuts (H t) (P t)) (K : ∀ t, Retainers (P t)) (Z : Bool→Set Plane)
    (hz : ∀ t, (Z t).Finite) (hrim : ∀ t, frontier (H t)⊆(K t).kept)
    (hsites : ∀ t, (sites (T t) : Set Plane)⊆(K t).kept ∪ Z t)
    (g : Fin 3→Plane ≃ᵢ Plane) (hP : ∀ i, g i '' P false i=P true i)
    (hpunct : ∀ i, g i '' (frontier (P false i) \ ((K false).kept ∪ Z false)) =
      frontier (P true i) \ ((K true).kept ∪ Z true)) :
    ∃ Q : Fin 3→Set Plane,
      (∀ i, (∃ n : ℕ, ∃ a b : Fin n→Plane, frontier (Q i) ⊆ ⋃ k, segment ℝ (a k) (b k)) ∧
        IsPreconnected (interior (Q i))) ∧
      (⋃ i,Q i)=H false ∧ (⋃ i,g i '' Q i)=H true ∧
      Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))) ∧
      Pairwise (fun i j => Disjoint (interior (g i '' Q i)) (interior (g j '' Q j))) := by
  classical
  let V (t : Bool) : Set Plane := (sites (T t) : Set Plane) ∪ (Z t ∪ (K t).ends)
  let cut (t : Bool) : Set Plane := (K t).kept ∪ Z t
  have hv (t : Bool) : (V t).Finite := (sites (T t)).finite_toSet.union ((hz t).union (K t).ends_finite)
  have siteV (t : Bool) : (sites (T t) : Set Plane)⊆V t := subset_union_left
  have zV (t : Bool) : Z t⊆V t := subset_union_left.trans subset_union_right
  have endsV (t : Bool) : (K t).ends⊆V t := subset_union_right.trans subset_union_right
  have cutV (t : Bool) : V t⊆cut t := by
    intro x hx
    rcases hx with hx|(hx|hx)
    · exact hsites t hx
    · exact Or.inr hx
    · exact Or.inl ((K t).ends_kept hx)
  let R (t : Bool) : OwnerRows (P t) (V t) :=
    Classical.choice (owner_rows_from_true_partition (h t) (T t) (V t) (hv t) (siteV t))
  let E := (t : Bool) × (R t).RealEdge
  let tag (e : E) := e.1
  let A (e : E) := (R e.1).realArc e.2
  let own (i : Fin 3) (e : E) := (A e).carrier⊆frontier (P (tag e) i)
  have ownSome (e : E) : ∃ i,own i e :=
    ⟨((R e.1).pick e.2).1,(R e.1).sub _ _⟩
  let d : FiniteSeams H P A tag :=
    { own := own
      embedded := by
        rintro ⟨t,e⟩ ⟨u,f⟩ hn ht
        change t=u at ht
        subst u
        exact (R t).physical_embedded (h t) (T t) (siteV t) e f (fun he => hn (he ▸ rfl))
      owned := ownSome
      exactRim := by
        intro t i
        ext x
        constructor
        · intro hx
          obtain ⟨k,hk⟩ := (R t).cover i x hx
          let e := (R t).edgeOf i k
          have he : ((R t).realArc e).carrier=((R t).arc i k).carrier := (R t).realArc_carrier e
          apply mem_ownerCycle.mpr
          refine ⟨⟨t,e⟩,rfl,?_,?_⟩
          · change ((R t).realArc e).carrier⊆frontier (P t i)
            rw [he]; exact (R t).sub i k
          · change x∈((R t).realArc e).carrier
            rw [he]; exact hk
        · intro hx
          obtain ⟨e,ht,ho,hx'⟩ := mem_ownerCycle.mp hx
          exact ht ▸ ho hx'
      kind := by
        rintro ⟨t,e⟩
        let u := (R t).pick e
        rcases true_row_type (h t) (T t) (R t) (K t) (siteV t) (endsV t) (hrim t) u.1 u.2 with
          hh | ⟨hi,j,hj,hs⟩
        · exact Or.inl hh
        · exact Or.inr ⟨hi,u.1,j,hj.symm,(R t).sub u.1 u.2,hs⟩ }
  let live (e : E) := Disjoint (Beta.arcOpen (A e)) (K (tag e)).kept
  have inactive (e : E) (hn : ¬live e) : (A e).IsStraight ∧ (A e).carrier⊆(K (tag e)).kept := by
    obtain ⟨t,e⟩ := e
    let u := (R t).pick e
    exact (true_row_kept_or_open_free (h t) (T t) (R t) (K t) (siteV t) (endsV t) u.1 u.2).resolve_left hn
  have r : ResidualCut d live (fun t _ => cut t) := by
    constructor
    · intro t i e he
      have hi := (inactive e.val he).2
      have hi' : (A e.val).carrier⊆(K t).kept :=
        Eq.mp (congrArg (fun u => (A e.val).carrier⊆(K u).kept) e.property.1) hi
      exact hi'.trans subset_union_left
    · intro t i e
      let f := e.val.val
      have hq := (R f.1).ends ((R f.1).pick f.2).1 ((R f.1).pick f.2).2
      have hh : (A f).start∈cut (tag f) ∧ (A f).finish∈cut (tag f) := ⟨cutV _ hq.1,cutV _ hq.2⟩
      exact Eq.mp (congrArg (fun u => (A f).start∈cut u ∧ (A f).finish∈cut u)
        (show tag f=t from e.val.property.1)) hh
    · intro t i e
      let f := e.val.val
      have hz' : Disjoint (Beta.arcOpen (A f)) (Z (tag f)) :=
        ((R f.1).avoids _ _).mono_right (zV _)
      have hh : Disjoint (Beta.arcOpen (A f)) (cut (tag f)) :=
        Set.disjoint_union_right.mpr ⟨e.property,hz'⟩
      exact Eq.mp (congrArg (fun u => Disjoint (Beta.arcOpen (A f)) (cut u))
        (show tag f=t from e.val.property.1)) hh
  exact d.polygonalize_live g live (fun e he => (inactive e he).1) (r.whole_matches g hpunct)
    hP (fun t => (h t).jordan_of_convex (hconv t)) hconv (fun t => (h t).jordan)
    (fun t => (h t).cover) (fun t => (h t).disj)

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.polygonalize_actual_finite_residual
