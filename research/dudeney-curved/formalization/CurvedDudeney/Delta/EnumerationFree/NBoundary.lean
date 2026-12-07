import CurvedDudeney.Delta.EnumerationFree.BoundaryOrbits
import Mathlib.GroupTheory.Abelianization.Defs

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open EnumerationFree
open scoped Classical BigOperators

section NGraph
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W} (E : ExteriorData S)

/-- The two actual caps are connected by a cross band. Contract that
band; every other physical band is an independent generator of N.
The reference is an actual pair ID, not an ambient owner ID. -/
abbrev NGenerator (a : Fin (2*E.m)) :=
  {j : Fin E.m // j ≠ (E.pairCount a).1}

abbrev NWord (a : Fin (2*E.m)) := FreeGroup (NGenerator E a)

theorem nGenerator_card (a : Fin (2*E.m)) :
    Fintype.card (NGenerator E a)=E.m-1 := by
  change Fintype.card {j : Fin E.m // ¬ j=(E.pairCount a).1}=E.m-1
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]

/-- Reindex the physical non-reference bands in the shared API. -/
def nGeneratorIndex (a : Fin (2*E.m)) : NGenerator E a ≃ Fin (E.m-1) :=
  Fintype.equivFinOfCardEq (nGenerator_card E a)

def nGeneratorWord (a : Fin (2*E.m)) (j : Fin E.m) : NWord E a :=
  if h : j=(E.pairCount a).1 then 1 else FreeGroup.of ⟨j,h⟩

def nBandLetter (a i : Fin (2*E.m)) : NWord E a :=
  if (E.pairCount i).2 then (nGeneratorWord E a (E.pairCount i).1)⁻¹
  else nGeneratorWord E a (E.pairCount i).1

theorem nBandLetter_mate (a i : Fin (2*E.m)) :
    nBandLetter E a (E.mate i)=(nBandLetter E a i)⁻¹ := by
  unfold nBandLetter
  rw [E.pairCountExact]
  cases (E.pairCount i).2 <;> simp

theorem nBandLetter_reference (a : Fin (2*E.m)) :
    nBandLetter E a a=1 := by
  simp [nBandLetter,nGeneratorWord]

theorem nBandLetter_reference_mate (a : Fin (2*E.m)) :
    nBandLetter E a (E.mate a)=1 := by
  rw [nBandLetter_mate,nBandLetter_reference,inv_one]

/-- The actual cross band needed for the contraction exists; its
direction is chosen from source to target. -/
theorem cross_band_exists : ∃ a, E.onSource a ∧ ¬ E.onSource (E.mate a) := by
  obtain ⟨i,hi⟩ := E.cross
  have hp : (E.leaf i).val.1 ≠ (E.leaf (E.mate i)).val.1 := by
    intro he
    exact hi ((E.placementExact i).symm.trans
      (he.trans (E.placementExact (E.mate i))))
  by_cases hs : E.onSource i
  · exact ⟨i,hs,fun ht => hp (hs.trans ht.symm)⟩
  · have hs' : (E.leaf i).val.1=.target := by
      cases h : (E.leaf i).val.1
      · exact (hs h).elim
      · rfl
    have ht : E.onSource (E.mate i) := by
      unfold ExteriorData.onSource
      cases h : (E.leaf (E.mate i)).val.1
      · rfl
      · exact (hp (hs'.trans h.symm)).elim
    refine ⟨E.mate i,ht,?_⟩
    rw [E.mate_involutive i]
    exact hs

def coherentPerm : Equiv.Perm (Fin (2*E.m)) :=
  (⟨E.mate,E.mate,E.mate_involutive,E.mate_involutive⟩ :
    Equiv.Perm (Fin (2*E.m))).trans E.next

theorem coherentPerm_apply (i : Fin (2*E.m)) :
    coherentPerm E i=E.next (E.mate i) := rfl

theorem coherentPerm_class (h : ∀ i, E.reverseEnds i=true)
    (i : Fin (2*E.m)) :
    (actualEndpointQuotient E).index i=
      (actualEndpointQuotient E).index (coherentPerm E i) := by
  simpa [ExteriorData.partnerVertex,h,coherentPerm_apply] using
    actualEndpoint_partner E i false

theorem endpointRelation_coherentPath (h : ∀ i, E.reverseEnds i=true)
    {i j : Fin (2*E.m)} (hr : E.endpointRelation i j) :
    Relation.ReflTransGen (fun a b => coherentPerm E a=b) i j := by
  have step (k : Fin (2*E.m)) (b : Bool) :
      Relation.ReflTransGen (fun a b => coherentPerm E a=b)
        (if b then E.next k else k) (E.partnerVertex k b) := by
    cases b
    · exact .single (by simp [ExteriorData.partnerVertex,h,coherentPerm_apply])
    · have hp := permutation_step_reverse (coherentPerm E) (E.mate k)
      have hstart : coherentPerm E (E.mate k)=E.next k := by
        rw [coherentPerm_apply,E.mate_involutive k]
      rw [hstart] at hp
      simpa [ExteriorData.partnerVertex,h] using hp
  rcases hr with ⟨k,b,rfl,rfl⟩ | ⟨k,b,rfl,rfl⟩
  · exact step k b
  · exact permutation_path_symmetric (coherentPerm E) (step k b)

/-- In the orientable case the coherent directed circuits themselves
are exactly the endpoint classes. This is stronger than an arbitrary
list satisfying membership without its traversal order. -/
theorem coherentPerm_exact (h : ∀ i, E.reverseEnds i=true)
    (i j : Fin (2*E.m)) :
    (actualEndpointQuotient E).index i=(actualEndpointQuotient E).index j ↔
      Relation.ReflTransGen (fun a b => coherentPerm E a=b) i j := by
  constructor
  · intro he
    have hp := ((actualEndpointQuotient E).exactClass i j).1 he
    clear he
    induction hp with
    | refl => exact .refl
    | tail _ hs ih => exact ih.trans (endpointRelation_coherentPath E h hs)
  · intro hp
    induction hp with
    | refl => rfl
    | tail _ hs ih =>
      rw [← hs]
      exact ih.trans (coherentPerm_class E h _)

/-- The contribution of a coherent circuit in the abelianization of
N's own free group (not its image in the ambient two-generator group).
Commutativity permits the actual orbit to be read as a finite set. -/
def nBoundaryAb (a : Fin (2*E.m)) (q : Fin (actualEndpointQuotient E).count) :
    Abelianization (NWord E a) :=
  ∏ i ∈ Finset.univ.filter (fun i => (actualEndpointQuotient E).index i=q),
    Abelianization.of (nBandLetter E a i)

/-- Each physical band occurs once in each direction across the full
set of coherent start flags, including the contracted reference band. -/
theorem nBandAb_product (a : Fin (2*E.m)) :
    (∏ i : Fin (2*E.m), Abelianization.of (nBandLetter E a i))=1 := by
  let f : Fin E.m × Bool → Abelianization (NWord E a) :=
    fun j => Abelianization.of (if j.2 then (nGeneratorWord E a j.1)⁻¹
      else nGeneratorWord E a j.1)
  calc
    _ = ∏ j : Fin E.m × Bool, f j :=
      Fintype.prod_equiv E.pairCount _ f (fun _ => rfl)
    _ = 1 := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_eq_one
      intro j _
      rw [Fintype.prod_bool]
      simp [f]

/-- Coherent boundary cancellation before any map to the ambient F2.
The orbit interpretation is provided by coherentPerm_exact when all
returns preserve the global orientation. -/
theorem nBoundaryAb_product (a : Fin (2*E.m)) :
    (∏ q : Fin (actualEndpointQuotient E).count, nBoundaryAb E a q)=1 := by
  unfold nBoundaryAb
  rw [Finset.prod_fiberwise]
  exact nBandAb_product E a

/-- Cancellation transports through every abelian image of N, with
the homomorphism factoring through N's own abelianization. -/
theorem nBoundaryAb_image_product {G : Type} [CommGroup G]
    (a : Fin (2*E.m)) (f : NWord E a →* G) :
    (∏ q : Fin (actualEndpointQuotient E).count,
      Abelianization.lift f (nBoundaryAb E a q))=1 := by
  rw [← map_prod,nBoundaryAb_product,map_one]

end NGraph
end CurvedDudeney.Delta
