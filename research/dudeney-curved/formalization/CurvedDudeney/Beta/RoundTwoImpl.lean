import CurvedDudeney.RecurrentContracts
import CurvedDudeney.Alpha.Transport

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Beta
open Set
open scoped BigOperators

/-! Second-round implementation. Every selection key is an owner/carrier
pair, never an arbitrary parametrization. The proofs below construct
the finite seeds and the exact two-colour saturation, and reduce the
remaining straight geometry to explicit local geometric statements. -/

theorem marked_finite {D : Three} {I : Incidence D} :
    {p : IntrinsicPoint D | Marked I p}.Finite := by
  classical
  let M : Finset (Fin 3 × Plane) := Finset.univ.biUnion fun i : Fin 3 =>
    ((I.marks .source i ∪ I.marks .target i).image fun x => (i,x))
  have hmem (p : IntrinsicPoint D) (hp : Marked I p) : (p.owner,p.point) ∈ M := by
    obtain ⟨c, hc⟩ := hp
    apply Finset.mem_biUnion.mpr
    refine ⟨p.owner, Finset.mem_univ _, Finset.mem_image.mpr ⟨p.point, ?_, rfl⟩⟩
    cases c with
    | source => exact Finset.mem_union.mpr (Or.inl hc)
    | target => exact Finset.mem_union.mpr (Or.inr hc)
  let f : {p : IntrinsicPoint D // Marked I p} → ↥M := fun p =>
    ⟨(p.val.owner,p.val.point), hmem p.val p.property⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact intrinsic_eq (congrArg (fun z => z.val.1) h)
      (congrArg (fun z => z.val.2) h)
  change Finite {p : IntrinsicPoint D // Marked I p}
  exact Finite.of_injective f hf

def listSelected {D : Three} (L : List (IntrinsicArc D)) (p : IntrinsicPoint D) : Prop :=
  ∃ a ∈ L, a.owner = p.owner ∧ p.point ∈ a.arc.carrier

def listContact {D : Three} (L : List (IntrinsicArc D)) (p q : IntrinsicPoint D) : Prop :=
  ¬ listSelected L p ∧ ¬ listSelected L q ∧ p.owner ≠ q.owner ∧
    ∃ c, physical c p = physical c q

def listSeeds {D : Three} (I : Incidence D) (L : List (IntrinsicArc D)) :
    Finset (IntrinsicPoint D) :=
  (marked_finite.subset (show {p : IntrinsicPoint D | Marked I p ∧ ¬ listSelected L p} ⊆
    {p : IntrinsicPoint D | Marked I p} from fun _ h => h.1)).toFinset

theorem listSeeds_exact {D : Three} (I : Incidence D) (L : List (IntrinsicArc D))
    (p : IntrinsicPoint D) :
    p ∈ listSeeds I L ↔ Marked I p ∧ ¬ listSelected L p := by
  classical
  simp [listSeeds]

/-- Given the finite selected family, this constructs the actual skeleton
with no residual-set or finiteness hypothesis. Both colours and marked
point-only contacts enter the reachability definition. -/
def skeletonFromList {D : Three} {I : Incidence D} (J : IncidenceGeometry I)
    (L : List (IntrinsicArc D)) (hL : ∀ a ∈ L, MaximalStraight a) : Skeleton I where
  marksIncluded := J.markedBoundary
  selected := L
  straight := fun a ha => (hL a ha).1
  seed := listSeeds I L
  residual := {p | ∃ q ∈ listSeeds I L, Relation.ReflTransGen (listContact L) q p}
  seedIncluded := fun p hp => ⟨p, hp, Relation.ReflTransGen.refl⟩

theorem skeletonFromList_seeds {D : Three} {I : Incidence D} (J : IncidenceGeometry I)
    (L : List (IntrinsicArc D)) (hL : ∀ a ∈ L, MaximalStraight a)
    (p : IntrinsicPoint D) :
    p ∈ (skeletonFromList J L hL).seed ↔ Marked I p ∧ ¬ Selected (skeletonFromList J L hL) p :=
  listSeeds_exact I L p

theorem skeletonFromList_residual {D : Three} {I : Incidence D} (J : IncidenceGeometry I)
    (L : List (IntrinsicArc D)) (hL : ∀ a ∈ L, MaximalStraight a)
    (p : IntrinsicPoint D) :
    p ∈ (skeletonFromList J L hL).residual ↔
      ∃ q ∈ (skeletonFromList J L hL).seed,
        Relation.ReflTransGen (ResidualContact (skeletonFromList J L hL)) q p :=
  Iff.rfl

theorem residual_outside_of_exact {D : Three} {I : Incidence D} {F : Skeleton I}
    (hs : ∀ p, p ∈ F.seed ↔ Marked I p ∧ ¬ Selected F p)
    (hr : ∀ p, p ∈ F.residual ↔ ∃ q ∈ F.seed, Relation.ReflTransGen (ResidualContact F) q p)
    {p : IntrinsicPoint D} (hp : p ∈ F.residual) : ¬ Selected F p := by
  obtain ⟨q, hq, ht⟩ := (hr p).mp hp
  induction ht with
  | refl => exact ((hs q).mp hq).2
  | tail _ h _ => exact h.2.1

theorem marks_match {D : Three} {I : Incidence D} (J : IncidenceGeometry I)
    {c : Placement} {p q : IntrinsicPoint D} (h : physical c p = physical c q) :
    p.point ∈ I.marks c p.owner ↔ q.point ∈ I.marks c q.owner := by
  rw [J.markExact c p, J.markExact c q, h]

/-- A marked straight germ is selected; ordinary contact preserves a
straight germ. These two geometric inputs suffice for nonlinearity of
the entire saturation, including contacts at marks of the other colour. -/
theorem residual_noStraight_of_local {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {F : Skeleton I}
    (hs : ∀ p, p ∈ F.seed ↔ Marked I p ∧ ¬ Selected F p)
    (hr : ∀ p, p ∈ F.residual ↔ ∃ q ∈ F.seed, Relation.ReflTransGen (ResidualContact F) q p)
    (hmarked : ∀ p, Marked I p → StraightGerm p → Selected F p)
    (hordinary : ∀ c p q, Ordinary I c p q → StraightGerm q → StraightGerm p) :
    ∀ p ∈ F.residual, ¬ StraightGerm p := by
  intro p hp
  obtain ⟨q, hq, ht⟩ := (hr p).mp hp
  clear hp
  induction ht with
  | refl =>
    intro h
    exact ((hs q).mp hq).2 (hmarked q ((hs q).mp hq).1 h)
  | @tail a b _ hab ih =>
    intro hb
    by_cases hm : Marked I b
    · exact hab.2.1 (hmarked b hm hb)
    · obtain ⟨_, _, hown, c, hphys⟩ := hab
      have hbmark : b.point ∉ I.marks c b.owner := fun h => hm ⟨c,h⟩
      have hamark : a.point ∉ I.marks c a.owner :=
        fun h => hbmark ((marks_match J hphys).mp h)
      exact ih (hordinary c a b ⟨hown,hphys,hamark,hbmark⟩ hb)

def straightKey {D : Three} (a : IntrinsicArc D) : Fin 3 × Set Plane :=
  (a.owner,a.arc.carrier)

def StraightReach {D : Three} (I : Incidence D) (a : IntrinsicArc D) : Prop :=
  MaximalStraight a ∧ ∃ b : IntrinsicArc D, MaximalStraight b ∧ MarkedArc I b ∧
    Relation.ReflTransGen StraightOverlap b a

def straightKeys {D : Three} (I : Incidence D) : Set (Fin 3 × Set Plane) :=
  straightKey '' {a : IntrinsicArc D | StraightReach I a}

theorem straightKey_eq_iff {D : Three} (a b : IntrinsicArc D) :
    straightKey a = straightKey b ↔ SameArc a b := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨h1,h2⟩
    exact Prod.ext h1 h2

theorem arcPhysical_eq_of_same {D : Three} {a b : IntrinsicArc D}
    (h : SameArc a b) (c : Placement) : arcPhysical c a = arcPhysical c b := by
  cases c <;> simp only [arcPhysical, h.1, h.2]

theorem markedArc_congr {D : Three} {I : Incidence D} {a b : IntrinsicArc D}
    (h : SameArc a b) : MarkedArc I a ↔ MarkedArc I b := by
  simp only [MarkedArc, h.1, h.2]

theorem overlap_replace_right {D : Three} {a b d : IntrinsicArc D}
    (h : StraightOverlap a b) (hbd : SameArc b d) (hd : MaximalStraight d) :
    StraightOverlap a d := by
  obtain ⟨ha,_,hne,c,x,y,hxy,hxa,hxb,hya,hyb⟩ := h
  refine ⟨ha,hd,?_,c,x,y,hxy,hxa,?_,hya,?_⟩
  · rw [← hbd.1]
    exact hne
  · rw [← arcPhysical_eq_of_same hbd]
    exact hxb
  · rw [← arcPhysical_eq_of_same hbd]
    exact hyb

theorem straightReach_congr {D : Three} {I : Incidence D} {a b : IntrinsicArc D}
    (h : StraightReach I a) (hab : SameArc a b) (hb : MaximalStraight b) :
    StraightReach I b := by
  obtain ⟨_,s,hs,hm,ht⟩ := h
  refine ⟨hb,?_⟩
  cases ht with
  | refl => exact ⟨b,hb,(markedArc_congr hab).mp hm,Relation.ReflTransGen.refl⟩
  | tail ht he => exact ⟨s,hs,hm,ht.tail (overlap_replace_right he hab hb)⟩

/-- One actual arc is chosen for each finite owner/carrier key, not for
each parametrization. The chosen list has exactly the prescribed reach. -/
theorem finite_straightKeys_list {D : Three} {I : Incidence D}
    (hfin : (straightKeys I).Finite) :
    ∃ L : List (IntrinsicArc D),
      (∀ a ∈ L, StraightReach I a) ∧
      ∀ a : IntrinsicArc D, MaximalStraight a →
        ((∃ b ∈ L, SameArc a b) ↔ StraightReach I a) := by
  classical
  letI : Fintype (straightKeys I) := hfin.fintype
  let rep : straightKeys I → IntrinsicArc D := fun k => Classical.choose k.property
  have hrep (k : straightKeys I) : StraightReach I (rep k) ∧ straightKey (rep k) = k.val :=
    Classical.choose_spec k.property
  let L : List (IntrinsicArc D) := (Finset.univ : Finset (straightKeys I)).toList.map rep
  refine ⟨L, ?_, ?_⟩
  · intro a ha
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    exact (hrep k).1
  · intro a ha
    constructor
    · rintro ⟨b,hb,hab⟩
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
      exact straightReach_congr (hrep k).1 ⟨hab.1.symm,hab.2.symm⟩ ha
    · intro hr
      let k : straightKeys I := ⟨straightKey a,⟨a,hr,rfl⟩⟩
      refine ⟨rep k,List.mem_map.mpr ⟨k,by simp,rfl⟩,?_⟩
      exact (straightKey_eq_iff a (rep k)).mp (hrep k).2.symm

/-- All non-geometric fields of the skeleton are constructed. Remaining
inputs are the three local geometric statements and finiteness of the
selected carrier keys. This is not the target construction theorem. -/
theorem skeleton_of_finite_straightKeys {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (hfin : (straightKeys I).Finite)
    (hmark : ∀ p : IntrinsicPoint D, Marked I p → StraightGerm p →
      ∃ a : IntrinsicArc D, StraightReach I a ∧ a.owner = p.owner ∧ p.point ∈ a.arc.carrier)
    (hlocal : ∀ c p q, Ordinary I c p q → StraightGerm q → StraightGerm p)
    (hclosed : ∀ c p q, Ordinary I c p q →
      ((∃ a : IntrinsicArc D, StraightReach I a ∧ a.owner = p.owner ∧ p.point ∈ a.arc.carrier) ↔
       (∃ a : IntrinsicArc D, StraightReach I a ∧ a.owner = q.owner ∧ q.point ∈ a.arc.carrier)))
    (houter : ∀ c (p : IntrinsicPoint D), physical c p ∈ frontier (outerRegion c) →
      ∃ a : IntrinsicArc D, StraightReach I a ∧ a.owner = p.owner ∧ p.point ∈ a.arc.carrier) :
    ∃ F : Skeleton I, SkeletonCertificate F := by
  obtain ⟨L,hL,hexact⟩ := finite_straightKeys_list hfin
  let hmax : ∀ a ∈ L, MaximalStraight a := fun a ha => (hL a ha).1
  let F := skeletonFromList J L hmax
  have hsel (p : IntrinsicPoint D) : Selected F p ↔
      ∃ a : IntrinsicArc D, StraightReach I a ∧ a.owner = p.owner ∧ p.point ∈ a.arc.carrier := by
    constructor
    · rintro ⟨a,ha,ho,hp⟩
      exact ⟨a,hL a ha,ho,hp⟩
    · rintro ⟨a,ha,ho,hp⟩
      obtain ⟨b,hb,hab⟩ := (hexact a ha.1).mpr ha
      exact ⟨b,hb,hab.1.symm.trans ho,hab.2 ▸ hp⟩
  have hs := skeletonFromList_seeds J L hmax
  have hr := skeletonFromList_residual J L hmax
  refine ⟨F,⟨hmax,?_,hs,hr,?_,?_,?_⟩⟩
  · intro a ha
    exact (hexact a ha).trans ⟨fun h => h.2,fun h => ⟨ha,h⟩⟩
  · intro c p q h
    exact (hsel p).trans ((hclosed c p q h).trans (hsel q).symm)
  · exact residual_noStraight_of_local J hs hr
      (fun p hm hg => (hsel p).mpr (hmark p hm hg)) hlocal
  · intro c p hp
    exact (hsel p).mpr (houter c p hp)

/-- A compact piece frontier, directly from the verified Alpha theorem. -/
theorem piece_frontier_compact (D : Three) (i : Fin 3) :
    IsCompact (frontier (D.pieces i)) :=
  (Alpha.jordanPieceTopology _ (D.jordan i)).1.of_isClosed_subset
    isClosed_frontier (frontier_subset_closure.trans
      (by rw [(Alpha.jordanPieceTopology _ (D.jordan i)).1.isClosed.closure_eq]))

theorem actual_phaseCore_nonempty {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) :
    ∃ (i : Fin 3) (c : Placement), (phaseCore R i c).Nonempty :=
  some_phaseCore_nonempty R (piece_frontier_compact D)

end CurvedDudeney.Beta
