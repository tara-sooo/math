import CurvedJ3.PhysicalSkeleton
import CurvedJ3.ExteriorReturn
import CurvedJ3.ReturnRecords

/-! # The actual two colored matchings and local charges of exterior cuts

States have a placement tag, an owner, and an actual point in the interior
of a selected maximal straight carrier. The carrier is recovered uniquely
from the point, so it need not be stored. On the actual states congruence
changes the placement; the seam switches the two interior neighbors and
fixes just the exterior and the genuine multisite through-occurrences. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set CurvedDudeney Straight Function
open scoped Classical

variable {X Y : Set Plane}

def host (X Y : Set Plane) : Bool → Set Plane | false => X | true => Y
def piece (D : Dissection X Y 3) : Bool → Fin 3 → Set Plane
  | false => D.pieces
  | true => fun i => D.motion i '' D.pieces i

structure System (D : Dissection X Y 3) where
  lengths : Set ℝ
  finite_lengths : lengths.Finite
  sourceConvex : Convex ℝ X
  targetConvex : Convex ℝ Y
  cuts : (b : Bool) → TwoCuts (host X Y b) (piece D b)
  sel : ∀ b, HostSelection (cuts b) lengths

/-- Construct from the user-facing geometry. No finite cut graph, straight
skeleton or match map is requested as data from the caller. -/
def systemOf {D : Dissection X Y 3} (hc : Convex ℝ X) (hc' : Convex ℝ Y)
    (ms mt : Finset Plane) : System D := by
  apply Classical.choice
  show Nonempty (System D)
  obtain ⟨s,t,L,hL,hS,hT,_⟩ := both_actual_selections hc hc' D ms mt
  let cuts : (b : Bool) → TwoCuts (host X Y b) (piece D b) := fun b => match b with
    | false => s
    | true => t
  exact ⟨⟨L,hL,hc,hc',cuts,fun b => by cases b <;> assumption⟩⟩

variable {D : Dissection X Y 3}

theorem partition (D : Dissection X Y 3) : (b : Bool) → Physical.Partition (host X Y b) (piece D b)
  | false => ⟨D.jordan,D.sourceCover,D.sourceDisjoint⟩
  | true => ⟨fun i => Alpha.jordanPiece_image (D.motion i).toHomeomorph (D.jordan i),
      D.targetCover,D.targetDisjoint⟩

theorem System.convex (d : System D) : ∀ b, Convex ℝ (host X Y b)
  | false => d.sourceConvex
  | true => d.targetConvex

def State (d : System D) := {u : Bool × Fin 3 × Plane //
  SelectedThrough (frontier (piece D u.1 u.2.1)) d.lengths u.2.2}

theorem state_frontier (d : System D) (u : State d) :
    u.1.2.2 ∈ frontier (piece D u.1.1 u.1.2.1) := by
  obtain ⟨A,hA,_,ht⟩ := u.2
  exact hA.2.1 ht.mem

theorem motionThrough (d : System D) (i : Fin 3) (x : Plane) :
    SelectedThrough (frontier (piece D false i)) d.lengths x ↔
    SelectedThrough (frontier (piece D true i)) d.lengths (D.motion i x) := by
  have hh : D.motion i '' frontier (D.pieces i) = frontier (D.motion i '' D.pieces i) :=
    (D.motion i).toHomeomorph.image_frontier _
  simpa only [piece,hh] using (selected_transport (D.motion i) (frontier (D.pieces i)) d.lengths x).2

def congruence (d : System D) : State d → State d
  | ⟨(false,i,x),hx⟩ => ⟨(true,i,D.motion i x),(motionThrough d i x).mp hx⟩
  | ⟨(true,i,x),hx⟩ => ⟨(false,i,(D.motion i).symm x),(motionThrough d i _).mpr (by simpa using hx)⟩

theorem congruence_involutive (d : System D) : Involutive (congruence d) := by
  rintro ⟨⟨b,i,x⟩,hx⟩
  cases b <;> apply Subtype.ext <;> simp [congruence]
theorem congruence_no_fixed (d : System D) (u : State d) : congruence d u ≠ u := by
  rintro he
  have hh := congrArg (fun z : State d => z.1.1) he
  obtain ⟨⟨b,i,x⟩,hx⟩ := u
  cases b <;> simp [congruence] at hh

def ordinary (d : System D) (b : Bool) (x : Plane) : Prop :=
  x ∈ interior (host X Y b) ∧ x ∉ Physical.sites (d.cuts b)

def mateRel (d : System D) (b : Bool) (x : Plane) (i j : Fin 3) : Prop :=
  if ordinary d b x then i ≠ j ∧ x ∈ piece D b i ∧ x ∈ piece D b j else i = j

theorem mate_symm (d : System D) {b x i j} (h : mateRel d b x i j) :
    mateRel d b x j i := by
  by_cases ho : ordinary d b x
  · rw [mateRel,if_pos ho] at h ⊢
    exact ⟨h.1.symm,h.2.2,h.2.1⟩
  · rw [mateRel,if_neg ho] at h ⊢
    exact h.symm

theorem mate_exists (d : System D) (u : State d) :
    ∃! j : Fin 3, mateRel d u.1.1 u.1.2.2 u.1.2.1 j := by
  let b := u.1.1
  let x := u.1.2.2
  let i := u.1.2.1
  let H := partition D b
  let T := d.cuts b
  change ∃! j, mateRel d b x i j
  by_cases ho : ordinary d b x
  · have hf : x ∈ frontier (piece D b i) := state_frontier d u
    have hi := (H.closed i).closure_eq.le (frontier_subset_closure hf)
    obtain ⟨j,hji,hj⟩ := H.other_owner hf ho.1
    have hm : mateRel d b x i j := by rw [mateRel,if_pos ho]; exact ⟨hji.symm,hi,hj⟩
    refine ⟨j,hm,?_⟩
    intro l hl
    change mateRel d b x i l at hl
    rw [mateRel,if_pos ho] at hl
    by_contra hlj
    exact ho.2 (Finset.mem_union_right _ ((Physical.mem_innerSites H T x).mpr
      ⟨ho.1,Physical.three_owners hji.symm hl.1 (Ne.symm hlj) hi hj hl.2.2⟩))
  · refine ⟨i,by simp [mateRel,ho],?_⟩
    intro j hj
    change mateRel d b x i j at hj
    rw [mateRel,if_neg ho] at hj
    exact hj.symm

def seam (d : System D) (u : State d) : State d := by
  let j := (mate_exists d u).choose
  have h : mateRel d u.1.1 u.1.2.2 u.1.2.1 j := (mate_exists d u).choose_spec.1
  refine ⟨(u.1.1,j,u.1.2.2),?_⟩
  by_cases ho : ordinary d u.1.1 u.1.2.2
  · rw [mateRel,if_pos ho] at h
    exact ((d.sel u.1.1).2.2 u.1.2.1 j h.1 u.1.2.2 h.2.1 h.2.2 ho.2).2.mp u.2
  · rw [mateRel,if_neg ho] at h
    exact h ▸ u.2

theorem seam_spec (d : System D) (u : State d) :
    mateRel d u.1.1 u.1.2.2 u.1.2.1 (seam d u).1.2.1 :=
  (mate_exists d u).choose_spec.1
@[simp] theorem seam_tag (d : System D) (u : State d) : (seam d u).1.1 = u.1.1 := rfl
@[simp] theorem seam_point (d : System D) (u : State d) : (seam d u).1.2.2 = u.1.2.2 := rfl

theorem seam_involutive (d : System D) : Involutive (seam d) := by
  intro u
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · exact (mate_exists d (seam d u)).unique (seam_spec d (seam d u)) (mate_symm d (seam_spec d u))
  · rfl

def exterior (d : System D) : Set (State d) := {u | u.1.2.2 ∈ frontier (host X Y u.1.1)}
def singular (d : System D) : Set (State d) := {u | u.1.2.2 ∈ Physical.sites (d.cuts u.1.1)}

theorem fixed_iff_terminal (d : System D) (u : State d) :
    seam d u = u ↔ u ∈ exterior d ∪ singular d := by
  have h := seam_spec d u
  have hf := state_frontier d u
  have hx := ((partition D u.1.1).closed u.1.2.1).closure_eq.le (frontier_subset_closure hf)
  have hx' := (partition D u.1.1).subset_host u.1.2.1 hx
  by_cases ho : ordinary d u.1.1 u.1.2.2
  · rw [mateRel,if_pos ho] at h
    constructor
    · intro he; exact (h.1 (congrArg (fun z : State d => z.1.2.1) he).symm).elim
    · rintro (he|hb)
      · exact (he.2 ho.1).elim
      · exact (ho.2 hb).elim
  · rw [mateRel,if_neg ho] at h
    have hs : seam d u = u := Subtype.ext (Prod.ext rfl (Prod.ext h.symm rfl))
    refine ⟨fun _ => ?_,fun _ => hs⟩
    by_cases hb : u.1.2.2 ∈ Physical.sites (d.cuts u.1.1)
    · exact Or.inr hb
    · exact Or.inl ⟨subset_closure hx',fun hi => ho ⟨hi,hb⟩⟩

def TaggedInterior (d : System D) := {v : Bool × Plane // v.2 ∈ Physical.innerSites (d.cuts v.1)}

instance taggedFinite (d : System D) : Finite (TaggedInterior d) := by
  let f : TaggedInterior d → (Σ b : Bool, ↥(Physical.innerSites (d.cuts b))) := fun v => ⟨v.1.1,⟨v.1.2,v.2⟩⟩
  exact Finite.of_injective f fun _ _ he => Subtype.ext (congrArg (fun z : Σ b : Bool,
    ↥(Physical.innerSites (d.cuts b)) => (z.1,z.2.1)) he)

theorem singular_is_inner (d : System D) {u : State d} (hu : u ∈ singular d) :
    u.1.2.2 ∈ Physical.innerSites (d.cuts u.1.1) := by
  obtain ⟨A,ha,_,ht⟩ := u.2
  let v : SingularState (d.cuts u.1.1) := ⟨(u.1.2.2,u.1.2.1,A),hu,ha,ht⟩
  exact (singularSiteEmbedding (partition D u.1.1) (d.convex _) _ v).2

theorem terminal_disjoint (d : System D) : Disjoint (exterior d) (singular d) := by
  apply disjoint_left.mpr
  intro u hE hB
  have hin := ((Physical.mem_innerSites (partition D u.1.1) _ _).1 (singular_is_inner d hB)).1
  exact hE.2 hin

def charge (d : System D) : ↥(singular d) ↪ TaggedInterior d := by
  let f : ↥(singular d) → TaggedInterior d := fun v =>
    ⟨(v.1.1.1,v.1.1.2.2),singular_is_inner d v.2⟩
  refine ⟨f,?_⟩
  rintro ⟨⟨⟨b,i,x⟩,hxi⟩,hs⟩ ⟨⟨⟨c,j,y⟩,hyj⟩,ht⟩ he
  have hh := congrArg Subtype.val he
  change (b,x) = (c,y) at hh
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
  obtain ⟨A,hA,_,ha⟩ := hxi
  obtain ⟨B,hB,_,hb⟩ := hyj
  let p : SingularState (d.cuts b) := ⟨(x,i,A),hs,hA,ha⟩
  let q : SingularState (d.cuts b) := ⟨(x,j,B),ht,hB,hb⟩
  let e := singularSiteEmbedding (partition D b) (d.convex b) (d.cuts b)
  have hidx : i = j := congrArg (fun u : SingularState (d.cuts b) => u.1.2.1)
    (e.injective (show e p = e q from Subtype.ext rfl))
  subst j
  rfl

def F (d : System D) := seam d ∘ congruence d
theorem injective_F (d : System D) : Injective (F d) :=
  (seam_involutive d).injective.comp (congruence_involutive d).injective

/-- The exceptional starts for the *actual* match maps have actual local
charges. The charge is the physical point of the first singular terminal,
and the intermediate actual itinerary contains no other terminal. -/
theorem anchored_exceptional (d : System D) :
    ∃ g : ↥(Return.exceptional (F d) (exterior d) (singular d)) ↪ TaggedInterior d,
      ∀ s, ∃ n : ℕ, 0 < n ∧ (F d)^[n] s.1 ∈ singular d ∧
        (∀ j, 0 < j → j < n → (F d)^[j] s.1 ∉ exterior d ∪ singular d) ∧
        (g s).1 = (((F d)^[n] s.1).1.1,((F d)^[n] s.1).1.2.2) := by
  let Z := ↥(Return.exceptional (F d) (exterior d) (singular d))
  choose t hp hh hno using fun s : Z => Return.singular_first_hit s.2
  let hit : Z → ↥(singular d) := fun s => ⟨(F d)^[t s] s.1,hh s⟩
  have hi : Injective hit := by
    intro u v he
    exact Subtype.ext (Return.first_arrival_injective (injective_F d) u.2.1 v.2.1 (hp u) (hp v)
      (fun j hj hk hjE => hno u j hj hk (Or.inl hjE))
      (fun j hj hk hjE => hno v j hj hk (Or.inl hjE)) (congrArg Subtype.val he)).2
  let g := (⟨hit,hi⟩ : Z ↪ ↥(singular d)).trans (charge d)
  exact ⟨g,fun s => ⟨t s,hp s,hh s,hno s,rfl⟩⟩

theorem finite_actual_exceptions (d : System D) :
    (Return.exceptional (F d) (exterior d) (singular d)).Finite := by
  obtain ⟨e,_⟩ := anchored_exceptional d
  exact Finite.of_injective _ e.injective

#print axioms systemOf
#print axioms congruence_involutive
#print axioms seam_involutive
#print axioms fixed_iff_terminal
#print axioms anchored_exceptional
#print axioms finite_actual_exceptions
end RegularPolygonJordan.Dynamics
