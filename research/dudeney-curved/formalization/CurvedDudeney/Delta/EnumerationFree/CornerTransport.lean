import CurvedDudeney.Delta.EnumerationFree.Ribbon

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open EnumerationFree
open scoped Classical

section Sites
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} (S : SynchronizedIncidence W)

def flagSite (f : RibbonFlag S.diagram) : DiagramSite S.diagram :=
  ⟨f.1.1,S.diagram.site f.1.1 f.1.2 f.2⟩

def flagPoint (f : RibbonFlag S.diagram) : Plane :=
  S.diagram.placedVertex f.1.1 f.1.2 f.2

theorem flagSite_eq_of_points (f g : RibbonFlag S.diagram)
    (hc : f.1.1=g.1.1) (hp : flagPoint S f=flagPoint S g) :
    flagSite S f=flagSite S g := by
  rcases f with ⟨⟨c,e⟩,b⟩
  rcases g with ⟨⟨d,f⟩,a⟩
  change c=d at hc
  subst d
  have h := (S.siteEq c e f b a).2 hp
  exact congrArg (fun s => (⟨c,s⟩ : DiagramSite S.diagram)) h

theorem flagSite_false (c : Placement) (e : Fin S.diagram.edgeCount) :
    flagSite S ((c,e),false)=flagSite S ((c,S.diagram.next.symm e),true) := by
  have h := S.siteNext c (S.diagram.next.symm e)
  rw [Equiv.apply_symm_apply] at h
  exact congrArg (fun s => (⟨c,s⟩ : DiagramSite S.diagram)) h.symm

/-- Congruent endpoint flags give the actual intrinsic corner edge,
including the initial endpoint via its predecessor in the owner cycle. -/
theorem flagSite_cross (e : Occurrence S.diagram) (b : Bool) :
    cornerLink S.diagram (flagSite S (e,b)) (flagSite S (congruent e,b)) := by
  rcases e with ⟨c,e⟩
  cases b
  · cases c
    · change cornerLink S.diagram (flagSite S ((.source,e),false))
        (flagSite S ((.target,e),false))
      rw [flagSite_false,flagSite_false]
      exact ⟨S.diagram.next.symm e,Or.inl ⟨rfl,rfl⟩⟩
    · change cornerLink S.diagram (flagSite S ((.target,e),false))
        (flagSite S ((.source,e),false))
      rw [flagSite_false,flagSite_false]
      exact ⟨S.diagram.next.symm e,Or.inr ⟨rfl,rfl⟩⟩
  · cases c
    · exact ⟨e,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨e,Or.inr ⟨rfl,rfl⟩⟩

theorem flagSite_overlap (e : Occurrence S.diagram) (b : Bool)
    (h : S.overlap.twin e≠e) :
    flagSite S (e,b)=flagSite S (S.overlap.twin e,
      if S.overlap.flip e then !b else b) := by
  apply flagSite_eq_of_points
  · exact (S.overlap.samePlacement e).symm
  · exact S.overlap.coords e b h

end Sites

section ComponentTransport
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} (C : CornerComponents E)

theorem alternating_path_component (P : EdgePath S.overlap) (b : Bool)
    (n : ℕ) (hn : n≤P.length) :
    C.component (flagSite S (P.edge 0,P.bit 0 b)) =
      C.component (flagSite S (P.edge n,P.bit n b)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n<P.length := by omega
    apply (ih (by omega)).trans
    rw [P.step n hlt,P.bitStep n b hlt]
    by_cases h : n%2=0
    · simp only [if_pos h]
      exact (C.exactComponent _ _).2
        (Relation.ReflTransGen.single (flagSite_cross S _ _))
    · simp only [if_neg h]
      rw [flagSite_overlap S _ _ (P.interiorNotLeaf n (by omega) hlt)]

theorem exteriorFlag_site (i : Fin (2*E.m)) (b : Bool) :
    flagSite S (exteriorFlag E i b)=E.siteOf (if b then E.next i else i) := by
  cases b
  · rfl
  · change flagSite S (exteriorFlag E i true)=
      flagSite S (exteriorFlag E (E.next i) false)
    apply flagSite_eq_of_points
    · exact (E.nextPlacement i).symm
    · exact (E.vertexEnd i).symm.trans (E.vertexStart (E.next i))

theorem endpoint_partner_component (i : Fin (2*E.m)) (b : Bool) :
    C.component (E.siteOf (if b then E.next i else i)) =
      C.component (E.siteOf (E.partnerVertex i b)) := by
  let P := syncPath S (E.leaf i)
  let bit := if b then !globalStartBit S (E.leaf i).val
    else globalStartBit S (E.leaf i).val
  have h := alternating_path_component C P bit P.length (le_refl _)
  have h0 : P.edge 0=(E.leaf i).val := Delta.occurrencePath_start _ _
  have h1 : P.edge P.length=(E.leaf (E.mate i)).val := by
    change (occurrencePath S.overlap (E.leaf i)).edge
      (occurrencePath S.overlap (E.leaf i)).length=_
    exact (Delta.occurrencePath_finish S.overlap (E.leaf i)).trans
      (congrArg Subtype.val (E.mateExact i).symm)
  have hb : P.bit P.length bit =
      if (b != E.reverseEnds i) then !globalStartBit S (E.leaf (E.mate i)).val
        else globalStartBit S (E.leaf (E.mate i)).val := E.bitExact i b
  rw [h0,P.initialBit,h1,hb] at h
  change C.component (flagSite S (exteriorFlag E i b)) =
    C.component (flagSite S (exteriorFlag E (E.mate i) (b != E.reverseEnds i))) at h
  rw [exteriorFlag_site,exteriorFlag_site] at h
  exact h

theorem endpointRelation_component {i j : Fin (2*E.m)}
    (h : E.endpointRelation i j) : C.component (E.siteOf i)=C.component (E.siteOf j) := by
  rcases h with ⟨k,b,rfl,rfl⟩ | ⟨k,b,rfl,rfl⟩
  · exact endpoint_partner_component C k b
  · exact (endpoint_partner_component C k b).symm

theorem endpointPath_component {i j : Fin (2*E.m)}
    (h : Relation.ReflTransGen E.endpointRelation i j) :
    C.component (E.siteOf i)=C.component (E.siteOf j) := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (endpointRelation_component C h)

/-- A canonical corner component for each actual endpoint class. -/
def endpointClassCorner (q : Fin (actualEndpointQuotient E).count) : Fin C.count :=
  C.component (E.siteOf (Classical.choose ((actualEndpointQuotient E).onto q)))

theorem endpointClassCorner_exact (i : Fin (2*E.m)) :
    endpointClassCorner C ((actualEndpointQuotient E).index i)=C.component (E.siteOf i) := by
  unfold endpointClassCorner
  apply endpointPath_component C
  apply ((actualEndpointQuotient E).exactClass _ _).1
  exact Classical.choose_spec ((actualEndpointQuotient E).onto ((actualEndpointQuotient E).index i))

/-- The sole remaining obligation in EndpointClasses is the
one-boundary theorem for each actual tree corner component. -/
def endpointClasses_of_treeBoundary
    (ht : ∀ q, C.rank q=0 → ∃! a, endpointClassCorner C a=q) :
    EndpointClasses C :=
  ⟨(actualEndpointQuotient E).count,(actualEndpointQuotient E).index,
    (actualEndpointQuotient E).onto,(actualEndpointQuotient E).exactClass,
    endpointClassCorner C,endpointClassCorner_exact C,ht⟩

end ComponentTransport
end CurvedDudeney.Delta
