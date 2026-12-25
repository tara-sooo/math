import CurvedJ3.PhysicalSkeleton
import CurvedJ3.ExteriorReturn

-- START ReturnRecords

/-! # Singular paths and separation of the regular return records -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Return
open Function Set Reversal
open scoped Classical

/-- Choose the first singular hit; the entire strict intermediate path
avoids both types of degree-one endpoint. The injection obtained by
cancelling visits therefore applies locally along these actual paths. -/
theorem singular_first_hit {X : Type*} {F : X → X} {E B : Set X} {x : X}
    (hx : x ∈ exceptional F E B) :
    ∃ n : ℕ, 0 < n ∧ F^[n] x ∈ B ∧ ∀ j, 0 < j → j < n → F^[j] x ∉ E ∪ B := by
  let P (n : ℕ) := 0 < n ∧ F^[n] x ∈ B ∧ ∀ j, 0 < j → j < n → F^[j] x ∉ E
  have hp : ∃ n, P n := hx.2
  let n := Nat.find hp
  obtain ⟨hn,hB,ha⟩ := (Nat.find_spec hp : P n)
  refine ⟨n,hn,hB,?_⟩
  intro j hj hjn H
  rcases H with h | h
  · exact ha j hj hjn h
  · have hp' : P j := ⟨hj,h,fun k hk hkj => ha k hk (hkj.trans hjn)⟩
    exact (not_le_of_gt hjn) (Nat.find_min' hp hp')

/-- Visits including time zero but excluding each path's final endpoint
cannot agree across different starts or time indices. -/
theorem same_regular_visit {X : Type*} {F : X → X} (hF : Injective F)
    {E B : Set X} {x x' y y' : X} {m n i j : ℕ} (hm : First F E B m x x')
    (hn : First F E B n y y') (hi : i < m) (hj : j < n)
    (he : F^[i] x = F^[j] y) : i = j ∧ x = y := by
  by_cases i0 : i = 0
  · subst i
    by_cases j0 : j = 0
    · subst j; exact ⟨rfl,he⟩
    · exact (hn.2.2.2.2 j (by omega) hj (Or.inl (he ▸ hm.1))).elim
  by_cases j0 : j = 0
  · subst j
    exact (hm.2.2.2.2 i (by omega) hi (Or.inl (he.symm ▸ hn.1))).elim
  exact first_arrival_injective hF hm.1 hn.1 (by omega) (by omega)
    (fun k hk hki hh => hm.2.2.2.2 k hk (hki.trans hi) (Or.inl hh))
    (fun k hk hkj hh => hn.2.2.2.2 k hk (hkj.trans hj) (Or.inl hh)) he

/-- If two visits coincide only after forgetting the placement tag (one
congruence edge), they are the very same edge traversed in reverse. -/
theorem reverse_regular_visit {X : Type*} {C I : X → X} {E B : Set X}
    (hC : Involutive C) (hI : Involutive I)
    (hE : ∀ p ∈ E, I p = p) (hB : ∀ p ∈ B, I p = p)
    {x x' y y' : X} {m n i j : ℕ} (hm : First (I ∘ C) E B m x x')
    (hn : First (I ∘ C) E B n y y') (hi : i < m) (hj : j < n)
    (he : C ((I ∘ C)^[i] x) = (I ∘ C)^[j] y) : i + j + 1 = m ∧ x' = y := by
  let F := I ∘ C
  let k := m-(i+1)
  have hkm : k < m := by dsimp [k]; omega
  have hmk : m-k = i+1 := by dsimp [k]; omega
  have hh := reverse_at (reverse_step hC hI) hkm.le x
  rw [hm.2.2.2.1,hE x' hm.2.1,hmk,iterate_succ_apply'] at hh
  change F^[k] x' = I (I (C (F^[i] x))) at hh
  rw [hI] at hh
  obtain ⟨hidx,hstart⟩ := same_regular_visit (hI.injective.comp hC.injective)
    (hm.reverse hC hI hE hB) hn hkm hj (hh.trans he)
  exact ⟨by dsimp [k] at hidx; omega,hstart⟩

#print axioms singular_first_hit
#print axioms same_regular_visit
#print axioms reverse_regular_visit
end RegularPolygonJordan.Return
-- END ReturnRecords
-- START LocalAtlas

/-! # One-step atlas derived from genuinely local Euclidean distance data

One does not need to prescribe disjoint chart domains, a global orientation,
or an extension isometry at each ordinary point. They are recovered from
pairwise distance preservation on a single neighborhood and its next-step
terminal/ordinary alternative. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Return
open Set Function
open scoped Classical

private theorem real_two_centers {a b u v : ℝ} (hab : a ≠ b)
    (ha : dist u a = dist v a) (hb : dist u b = dist v b) : u = v := by
  simp only [Real.dist_eq, abs_eq_abs] at ha hb
  rcases ha with h | h
  · linarith
  rcases hb with h' | h'
  · linarith
  · exfalso; apply hab; linarith

private theorem open_two_points {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U) :
    ∃ y ∈ U, x ≠ y := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨x+r/2,hs ?_,?_⟩
  · rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  · linarith

def real_translate (c : ℝ) : ℝ ≃ᵢ ℝ where
  toFun := fun t => t+c
  invFun := fun t => t-c
  left_inv := fun t => by ring
  right_inv := fun t => by ring
  isometry_toFun := isometry_iff_dist_eq.mpr fun u v => by
    simp only [Real.dist_eq,add_sub_add_right_eq_sub]

def real_reflect (c : ℝ) : ℝ ≃ᵢ ℝ where
  toFun := fun t => c-t
  invFun := fun t => c-t
  left_inv := fun t => by ring
  right_inv := fun t => by ring
  isometry_toFun := isometry_iff_dist_eq.mpr fun u v => by
    rw [Real.dist_eq,Real.dist_eq,show c-u-(c-v) = -(u-v) by ring,abs_neg]

/-- Distance preservation on any neighborhood implies agreement there with
one of the two global types of line isometry, without a surjectivity
assumption on the original function. -/
theorem local_distance_extension {F : ℝ → ℝ} {U : Set ℝ} {x : ℝ} (hU : IsOpen U)
    (hx : x ∈ U) (d : ∀ s ∈ U, ∀ t ∈ U, dist (F s) (F t) = dist s t) :
    ∃ g : ℝ ≃ᵢ ℝ, EqOn F g U := by
  obtain ⟨y,hy,hxy⟩ := open_two_points hU hx
  have h : |F y - F x| = |y-x| := d y hy x hx
  have agree (g : ℝ ≃ᵢ ℝ) (hxg : F x = g x) (hyg : F y = g y) : EqOn F g U := by
    intro t ht
    apply real_two_centers (g.injective.ne hxy)
    · rw [← hxg,d t ht x hx,hxg,g.dist_eq]
    · rw [← hyg,d t ht y hy,hyg,g.dist_eq]
  rcases abs_eq_abs.mp h with hs | hs
  · let g := real_translate (F x-x)
    refine ⟨g,agree g ?_ ?_⟩
    · change F x = x+(F x-x); ring
    · change F y = y+(F x-x); linarith
  · let g := real_reflect (F x+x)
    refine ⟨g,agree g ?_ ?_⟩
    · change F x = F x+x-x; ring
    · change F y = F x+x-y; linarith

private theorem eq_isometries_on_open {g h : ℝ ≃ᵢ ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hU' : U.Nonempty) (eq : EqOn g h U) : g = h := by
  obtain ⟨x,hx⟩ := hU'
  obtain ⟨y,hy,hxy⟩ := open_two_points hU hx
  apply IsometryEquiv.ext
  intro z
  apply real_two_centers (h.injective.ne hxy)
  · rw [← eq hx,g.dist_eq,eq hx,h.dist_eq]
  · rw [← eq hy,g.dist_eq,eq hy,h.dist_eq]

/-- Relative to actual one-dimensional coordinates, these are strictly
one-step local hypotheses. The regular end result is not in the input. -/
def LocalDistance (F : ℝ → ℝ) (S E B : Set ℝ) : Prop :=
  ∀ x ∈ S, F x ∉ B → ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
    (∀ s ∈ U, ∀ t ∈ U, dist (F s) (F t) = dist s t) ∧
    ((∀ z ∈ U, F z ∈ E) ∨ (∀ z ∈ U, F z ∉ E))

/-- All chart domains can be recovered canonically by grouping local
isometries by their global line extension and terminal bit. Thus artificial
subdivision points do not create spurious singularities. -/
def atlasOfLocalDistance {F : ℝ → ℝ} {S E B : Set ℝ} (L : LocalDistance F S E B) :
    Atlas F S E B ((ℝ ≃ᵢ ℝ) × Bool) := by
  let K := (ℝ ≃ᵢ ℝ) × Bool
  let raw (k : K) := {z : ℝ | F z = k.1 z ∧ (F z ∈ E ↔ k.2 = true)}
  let D (k : K) := interior (raw k)
  have inside (k : K) {z : ℝ} (hz : z ∈ D k) :
      F z = k.1 z ∧ (F z ∈ E ↔ k.2 = true) := (show z ∈ raw k from interior_subset hz)
  refine {
    dom := D
    isOpen_dom := fun _ => isOpen_interior
    disj := ?_
    covers := ?_
    isom := Prod.fst
    step := fun k _ hz => (inside k hz).1
    kind := ?_ }
  · intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    have heq : i.1 = j.1 := eq_isometries_on_open (isOpen_interior.inter isOpen_interior)
      (show (D i ∩ D j).Nonempty from ⟨x,hx,hy⟩)
      (fun _ hz => (inside i hz.1).1.symm.trans (inside j hz.2).1)
    have hb := (inside i hx).2.symm.trans (inside j hy).2
    have hb' : i.2 = j.2 := by
      cases h1 : i.2 <;> cases h2 : j.2 <;> simp_all
    exact hij (Prod.ext heq hb')
  · intro x hx hn
    obtain ⟨U,hU,hxU,hd,hkind⟩ := L x hx hn
    obtain ⟨g,hg⟩ := local_distance_extension hU hxU hd
    rcases hkind with hor | hor
    · refine ⟨(g,true),hU.subset_interior_iff.mpr ?_ hxU⟩
      exact fun z hz => ⟨hg hz,iff_of_true (hor z hz) rfl⟩
    · refine ⟨(g,false),hU.subset_interior_iff.mpr ?_ hxU⟩
      exact fun z hz => ⟨hg hz,iff_of_false (hor z hz) (show false ≠ true by decide)⟩
  · intro k
    cases h : k.2 with
    | true => exact Or.inl fun _ hz => (inside k hz).2.mpr h
    | false => exact Or.inr fun _ hz hh => by have := (inside k hz).2.mp hh; simp_all

#print axioms local_distance_extension
#print axioms atlasOfLocalDistance
end RegularPolygonJordan.Return
-- END LocalAtlas
-- START ActualDynamics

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
-- END ActualDynamics
-- START LocalPhysical

/-! # Genuine local one-step charts on the physical straight skeleton -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set CurvedDudeney Straight Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

/-- At an ordinary state, the neighboring owner is locally constant along
the current material, and exterior versus interior cannot switch without
a genuine singularity. At exterior points this follows from finite closed
coverage, not a differentiable description of the rim. -/
theorem local_seam (d : System D) (b : Bool) (i : Fin 3) (x : Plane)
    (sx : SelectedThrough (frontier (piece D b i)) d.lengths x)
    (hn : x ∉ Physical.sites (d.cuts b)) :
    ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧ ∀ y (sy : SelectedThrough (frontier (piece D b i)) d.lengths y),
      y ∈ U → (seam d ⟨(b,i,y),sy⟩).1.2.1 = (seam d ⟨(b,i,x),sx⟩).1.2.1 ∧
        (y ∈ frontier (host X Y b) ↔ x ∈ frontier (host X Y b)) ∧ y ∉ Physical.sites (d.cuts b) := by
  let u : State d := ⟨(b,i,x),sx⟩
  let T := d.cuts b
  let H := partition D b
  have hf : x ∈ frontier (piece D b i) := state_frontier d u
  have hx := (H.closed i).closure_eq.le (frontier_subset_closure hf)
  by_cases hI : x ∈ interior (host X Y b)
  · let j := (seam d u).1.2.1
    have hj := seam_spec d u
    change mateRel d b x i j at hj
    have ho : ordinary d b x := ⟨hI,hn⟩
    rw [mateRel,if_pos ho] at hj
    have only (l : Fin 3) (hl : x ∈ piece D b l) : l = i ∨ l = j := by
      by_contra! HH
      exact hn (Finset.mem_union_right _ ((Physical.mem_innerSites H T x).mpr
        ⟨hI,Physical.three_owners hj.1 HH.1.symm HH.2.symm hx hj.2.2 hl⟩))
    obtain ⟨V,hV,hxV,hvi,_,_,he⟩ := H.ordinary hI hj.1 hx hj.2.2 only
    let U := V ∩ ((Physical.sites T : Finset Plane) : Set Plane)ᶜ
    refine ⟨U,hV.inter (Physical.sites T).finite_toSet.isClosed.isOpen_compl,⟨hxV,hn⟩,?_⟩
    intro y sy hy
    let v : State d := ⟨(b,i,y),sy⟩
    have hf' : y ∈ frontier (piece D b i) := state_frontier d v
    have hfy := (he.le ⟨hf',hy.1⟩).1
    have hio : ordinary d b y := ⟨hvi hy.1,hy.2⟩
    have hyj : mateRel d b y i j := by
      rw [mateRel,if_pos hio]
      exact ⟨hj.1,(H.closed i).closure_eq.le hf'.1,(H.closed j).closure_eq.le hfy.1⟩
    exact ⟨(mate_exists d v).unique (seam_spec d v) hyj,
      iff_of_false (fun hr => hr.2 hio.1) (fun hr => hr.2 hI),hy.2⟩
  · have hr : x ∈ frontier (host X Y b) := ⟨subset_closure (H.subset_host i hx),hI⟩
    have only (j : Fin 3) (hj : j ≠ i) : x ∉ piece D b j := by
      intro h
      exact hn (Finset.mem_union_left _ ((Physical.mem_rimSites H T x).mpr
        ⟨hr,Physical.two_le_owners hj h hx⟩))
    let U := ⋂ j : {j : Fin 3 // j ≠ i}, (piece D b j.1)ᶜ
    have hu : IsOpen U := isOpen_iInter_of_finite fun j => (H.closed j.1).isOpen_compl
    refine ⟨U,hu,mem_iInter.mpr (fun j => only j j.2),?_⟩
    intro y sy hy
    let v : State d := ⟨(b,i,y),sy⟩
    have hf' : y ∈ frontier (piece D b i) := state_frontier d v
    have hiy : y ∉ interior (host X Y b) := by
      intro hin
      obtain ⟨j,hj,hyp⟩ := H.other_owner hf' hin
      exact mem_iInter.mp hy ⟨j,hj⟩ hyp
    have hyr : y ∈ frontier (host X Y b) :=
      ⟨subset_closure (H.subset_host i ((H.closed i).closure_eq.le hf'.1)),hiy⟩
    have fv := (fixed_iff_terminal d v).2 (Or.inl hyr)
    have fu := (fixed_iff_terminal d u).2 (Or.inl hr)
    refine ⟨?_,iff_of_true hyr hr,?_⟩
    · change (seam d v).1.2.1 = (seam d u).1.2.1
      rw [fv,fu]
    · intro hh
      exact hiy ((Physical.mem_innerSites H T y).mp (singular_is_inner d (u:=v) hh)).1

/-- The carrier represented by an actual state is uniquely determined by
its owner and spatial point. -/
def carrier (d : System D) (u : State d) : Set Plane := u.2.choose
theorem carrier_spec (d : System D) (u : State d) :
    MaximalIn (frontier (piece D u.1.1 u.1.2.1)) (carrier d u) ∧
    Metric.diam (carrier d u) ∈ d.lengths ∧ Through (carrier d u) u.1.2.2 := u.2.choose_spec

/-- Along one boundary circle the actual containing carrier cannot change
locally at any straight-through state, not even if other marked carriers
end nearby. -/
theorem local_carrier (d : System D) (b : Bool) (i : Fin 3) (x : Plane)
    (sx : SelectedThrough (frontier (piece D b i)) d.lengths x) :
    ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧ ∀ y (sy : SelectedThrough (frontier (piece D b i)) d.lengths y),
      y ∈ U → carrier d ⟨(b,i,y),sy⟩ = carrier d ⟨(b,i,x),sx⟩ := by
  let u : State d := ⟨(b,i,x),sx⟩
  let c := carrier d u
  have h := carrier_spec d u
  obtain ⟨p,q,hpq,hA,hx,hxp,hxq⟩ := h.2.2
  let a := Beta.segmentArc p q hpq
  have he : a.carrier = segment ℝ p q := Beta.segmentArc_carrier _ _ _
  have h0 : a.start = p := Beta.segmentArc_start _ _ _
  have h1 : a.finish = q := Beta.segmentArc_finish _ _ _
  have hc := (Alpha.jordanPieceTopology _ ((partition D b).jordan i)).2.2.2.2
  obtain ⟨U,hU,hrel⟩ := arcOpen_in_curve a hc (he.le.trans (hA.trans h.1.2.1))
  have hx' : x ∈ Beta.arcOpen a := by
    refine ⟨he.ge hx,?_⟩
    rw [h0,h1]
    simpa only [mem_insert_iff,mem_singleton_iff,not_or] using And.intro hxp hxq
  refine ⟨U,hU,(hrel.ge hx').2,?_⟩
  intro y sy hy
  let v : State d := ⟨(b,i,y),sy⟩
  have hf : y ∈ frontier (piece D b i) := state_frontier d v
  have hh := hrel.le ⟨hf,hy⟩
  have hn := hh.2
  rw [h0,h1] at hn
  have hne : y ≠ p ∧ y ≠ q := by simpa only [mem_insert_iff,mem_singleton_iff,not_or] using hn
  have hyc : Through c y := ⟨p,q,hpq,hA,he.le hh.1,hne.1,hne.2⟩
  have hv := carrier_spec d v
  exact (unique_maximal_of_through hc h.1 hv.1 hyc hv.2.2.mem).symm

#print axioms local_seam
#print axioms local_carrier
end RegularPolygonJordan.Dynamics
-- END LocalPhysical
