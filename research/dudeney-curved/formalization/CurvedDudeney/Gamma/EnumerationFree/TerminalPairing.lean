import CurvedDudeney.Gamma.EnumerationFree.CarrierOverlap

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Gamma
open EnumerationFree
open scoped Classical

section FiniteTerminals
variable {X : Type} (C I : X → X) (P : Finset X)
  (paths : ∀ q : P, Delta.FirstStop C I q.val)

/-- Only the saturated union of the known finite first-stop paths is
finite. No assumption is made on the ambient point space. -/
def passTerminals : Finset X :=
  (passPathUnion C I P paths).filter (fun x => I x = x)

theorem pass_subset_terminals (hP : ∀ q∈P, I q=q) :
    P ⊆ passTerminals C I P paths := by
  intro x hx
  apply Finset.mem_filter.mpr
  exact ⟨(mem_passPathUnion C I P paths x).mpr
    ⟨⟨x,hx⟩,0,Nat.zero_le _,Delta.alternatingWalk_zero _ _ _⟩,hP x hx⟩

/-- A terminal in the saturated union is an endpoint, never a
strictly intermediate point of any of the chosen first-stop paths.
If it is not a seed, reversing that path returns to a seed. -/
theorem terminal_path_exists
    (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hP : ∀ q∈P, I q=q) (x : X) (hx : x ∈ passTerminals C I P paths) :
    ∃ p : Delta.FirstStop C I x,
      Delta.alternatingWalk C I x p.length ∈ passTerminals C I P paths ∧
        (x ∉ P → Delta.alternatingWalk C I x p.length ∈ P) := by
  have ht := Finset.mem_filter.mp hx
  obtain ⟨q,j,hj,he⟩ := (mem_passPathUnion C I P paths x).mp ht.1
  by_cases h0 : j=0
  · subst j
    rw [Delta.alternatingWalk_zero] at he
    subst x
    refine ⟨paths q,?_,fun hn => (hn q.property).elim⟩
    exact Finset.mem_filter.mpr ⟨
      (mem_passPathUnion C I P paths _).mpr ⟨q,(paths q).length,le_rfl,rfl⟩,
      (paths q).last⟩
  · have hl : j=(paths q).length := by
      by_contra hn
      exact (paths q).interior j (by omega) (by omega) (he.symm ▸ ht.2)
    subst j
    subst x
    let p := (paths q).reverse hC hI (hP q.val q.property)
    have he : Delta.alternatingWalk C I
        (Delta.alternatingWalk C I q.val (paths q).length) p.length = q.val :=
      (paths q).reverse_end hC hI
    refine ⟨p,?_,?_⟩
    · rw [he]
      exact pass_subset_terminals C I P paths hP q.property
    · intro _
      rw [he]
      exact q.property

def terminalPath (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hP : ∀ q∈P, I q=q) (x : {x : X // x∈passTerminals C I P paths}) :
    Delta.FirstStop C I x.val :=
  Classical.choose (terminal_path_exists C I P paths hC hI hP x.val x.property)

theorem terminalPath_spec (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hP : ∀ q∈P, I q=q) (x : {x : X // x∈passTerminals C I P paths}) :
    Delta.alternatingWalk C I x.val (terminalPath C I P paths hC hI hP x).length ∈
        passTerminals C I P paths ∧
      (x.val ∉ P → Delta.alternatingWalk C I x.val
        (terminalPath C I P paths hC hI hP x).length ∈ P) :=
  Classical.choose_spec (terminal_path_exists C I P paths hC hI hP x.val x.property)

/-- Pair endpoints using the forced stopping length. The partner map
is defined on a finite set even when C and I act on an infinite space. -/
def terminalPartner (hC : Function.Involutive C) (hI : Function.Involutive I)
    (hP : ∀ q∈P, I q=q) (x : {x : X // x∈passTerminals C I P paths}) :
    {x : X // x∈passTerminals C I P paths} :=
  ⟨Delta.alternatingWalk C I x.val (terminalPath C I P paths hC hI hP x).length,
    (terminalPath_spec C I P paths hC hI hP x).1⟩

theorem terminalPartner_involutive (hC : Function.Involutive C)
    (hI : Function.Involutive I) (hP : ∀ q∈P, I q=q) :
    Function.Involutive (terminalPartner C I P paths hC hI hP) := by
  intro x
  let p := terminalPath C I P paths hC hI hP x
  let y := terminalPartner C I P paths hC hI hP x
  let q := terminalPath C I P paths hC hI hP y
  let r : Delta.FirstStop C I y.val :=
    p.reverse hC hI (Finset.mem_filter.mp x.property).2
  have hlen : q.length=p.length := q.length_unique r
  apply Subtype.ext
  change Delta.alternatingWalk C I y.val q.length = x.val
  rw [hlen]
  exact p.reverse_end hC hI

theorem terminalPartner_ne (hC : Function.Involutive C) (hI : Function.Involutive I)
    (freeC : ∀ x, C x ≠ x) (hP : ∀ q∈P, I q=q)
    (x : {x : X // x∈passTerminals C I P paths}) :
    terminalPartner C I P paths hC hI hP x ≠ x := by
  intro he
  exact (terminalPath C I P paths hC hI hP x).end_ne hC hI freeC
    (congrArg Subtype.val he)

/-- Every non-seed terminal pairs with a seed. Injectivity of the
partner and evenness of all terminal pairs prove the required budget
and parity without counting any ambient continuous states. -/
theorem terminal_count (hC : Function.Involutive C) (hI : Function.Involutive I)
    (freeC : ∀ x, C x ≠ x) (hP : ∀ q∈P, I q=q) :
    (passTerminals C I P paths \ P).card ≤ P.card ∧
      (passTerminals C I P paths \ P).card % 2 = P.card % 2 := by
  classical
  let T := passTerminals C I P paths
  let R := T \ P
  let incl : {x : X // x ∈ R} → {x : X // x ∈ T} :=
    fun x => ⟨x.val,(Finset.mem_sdiff.mp x.property).1⟩
  let pair := terminalPartner C I P paths hC hI hP
  have hp : Function.Involutive pair := terminalPartner_involutive C I P paths hC hI hP
  let f : {x : X // x ∈ R} → {x : X // x ∈ P} := fun x =>
    ⟨(pair (incl x)).val,
      (terminalPath_spec C I P paths hC hI hP (incl x)).2
        (Finset.mem_sdiff.mp x.property).2⟩
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have hv : (f x).val = (f y).val :=
      congrArg (fun z : {z : X // z ∈ P} => z.val) h
    have he : pair (incl x) = pair (incl y) := Subtype.ext hv
    have hi' : incl x = incl y := hp.injective he
    exact congrArg (fun z : {z : X // z ∈ T} => z.val) hi'
  have hbound : R.card ≤ P.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi
  obtain ⟨n,hn⟩ := paired_card_even pair hp
    (terminalPartner_ne C I P paths hC hI freeC hP)
  have heven : T.card=2*n := by simpa only [Fintype.card_coe] using hn
  have hsub : P ⊆ T := pass_subset_terminals C I P paths hP
  have hsum : R.card+P.card=T.card := Finset.card_sdiff_add_card_eq_card hsub
  change R.card ≤ P.card ∧ R.card % 2 = P.card % 2
  exact ⟨hbound,by omega⟩

end FiniteTerminals

section ActualCuts
variable {D : Three} {J : Incidence D} {F : Skeleton J} {W : WholeArcPartition F}

/-- Construct the exact shared pass-cut data once the genuinely
geometric inputs have been supplied: the pass set and its bound,
regular overlap existence, terminal overlap exclusion and finite
first returns. Closure, simplicity, exterior bound and parity are
proved here, not taken as additional inputs. -/
def passCuts_of_firstStops (G : IncidenceGeometry J)
    (P : Finset (CarrierState W))
    (hP : ∀ x, x∈P ↔ carrierPass x) (hbound : P.card ≤ 2)
    (hex : ∀ x : CarrierState W, carrierRegular x → ∃ y, carrierOverlap x y)
    (hterminal : ∀ x y : CarrierState W, carrierOverlap x y → carrierRegular x)
    (paths : ∀ q : P, Delta.FirstStop carrierC (carrierIOf hex) q.val) :
    PassCuts W := by
  classical
  let I := carrierIOf hex
  have hI : Function.Involutive I := carrierIOf_involutive G hex
  have hfix (x : CarrierState W) : I x=x ↔ carrierPass x ∨ carrierExterior x :=
    carrierIOf_fixed hex x
  have hseed : ∀ q∈P, I q=q := fun q hq => (hfix q).mpr (Or.inl ((hP q).mp hq))
  let U := passPathUnion carrierC I P paths
  let T := passTerminals carrierC I P paths
  let R := U.filter carrierExterior
  have hR : R = T \ P := by
    ext x
    change (x ∈ U.filter carrierExterior) ↔ x ∈ T \ P
    rw [Finset.mem_filter,Finset.mem_sdiff]
    change (x∈U ∧ carrierExterior x) ↔ x∈U.filter (fun z => I z=z) ∧ x∉P
    rw [Finset.mem_filter,hfix,hP]
    constructor
    · rintro ⟨hu,he⟩
      exact ⟨⟨hu,Or.inr he⟩,fun hp => he.2 hp.1⟩
    · rintro ⟨⟨hu,hp|he⟩,hn⟩
      · exact (hn hp).elim
      · exact ⟨hu,he⟩
  have hc := terminal_count carrierC I P paths carrierC_involutive hI carrierC_ne hseed
  have hcount : R.card ≤ P.card ∧ R.card % 2 = P.card % 2 := by
    rw [hR]
    exact hc
  refine {
    passes := P
    exactPass := hP
    passBound := hbound
    paths := fun q => openItinerary_of_firstStop I hI hfix
      (fun x hn => (carrierIOf_exact G hex hterminal x (I x)).mpr ⟨rfl,Ne.symm hn⟩)
      q.val (Or.inl ((hP q.val).mp q.property)) (paths q)
    cuts := U
    exactCuts := ?_
    cutClosed := ?_
    exteriorCuts := R
    exteriorExact := fun x => Finset.mem_filter
    exteriorBound := hcount.1
    parity := hcount.2 }
  · intro x
    exact mem_passPathUnion carrierC I P paths x
  · intro x hx y hy
    have hclose := passPathUnion_closed carrierC I P paths carrierC_involutive hI hseed x hx
    rcases hy with hy|hy
    · rw [(carrierC_exact x y).mp hy]
      exact hclose.1
    · rw [← ((carrierIOf_exact G hex hterminal x y).mp hy).1]
      exact hclose.2

end ActualCuts
end CurvedDudeney.Gamma
