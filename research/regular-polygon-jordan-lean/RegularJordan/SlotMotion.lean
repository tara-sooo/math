import RegularJordan.PhysicalTrace
import RegularJordan.HorizontalRank
import RegularJordan.ClosedIncidence
import Mathlib.Data.Finite.Prod

/-! Project physically legal contacts of the actual residual owner slots
into the incidence graph. A horizontal step is equality of the old
physical coordinate, not a free action of all the owner isometries. The
graph includes a distinct vertical edge for each numbered interval (and
each uncut cylinder), even when owners or transformations coincide. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.SlotMotion
open Set Function Relation Incidence ClosedIncidence
variable {X I D : Type*} [MetricSpace X]
variable (owner : D → I) (motion : I → X ≃ᵢ X) (A : D → Set X)

def mapAt (b : Bool) (d : D) : X ≃ᵢ X :=
  if b then motion (owner d) else IsometryEquiv.refl X

def placed (b : Bool) (d : D) : Set X := mapAt owner motion b d '' A d

structure Point (A : D → Set X) where
  level : Bool
  slot : D
  intrinsic : X
  inside : intrinsic ∈ A slot

def position (a : Point A) : X := mapAt owner motion a.level a.slot a.intrinsic

def regionAt (b : Bool) (d : D) := region (placed owner motion A b) d

abbrev Vertex := range (regionAt owner motion A false) ⊕ range (regionAt owner motion A true)
def left (d : D) : Vertex owner motion A := .inl ⟨_,d,rfl⟩
def right (d : D) : Vertex owner motion A := .inr ⟨_,d,rfl⟩
def atLevel (b : Bool) (d : D) : Vertex owner motion A :=
  if b then right owner motion A d else left owner motion A d
def loc (a : Point A) := atLevel owner motion A a.level a.slot

theorem same_region [Finite D] (closed : ∀ d, IsClosed (A d))
    (connected : ∀ d,IsPreconnected (A d)) (b : Bool) {d e : D} {x : X}
    (hd : x∈placed owner motion A b d) (he : x∈placed owner motion A b e) :
    regionAt owner motion A b d=regionAt owner motion A b e := by
  let f := placed owner motion A b
  have hc (i : D) : IsClosed (f i) :=
    (mapAt owner motion b i).toHomeomorph.isClosedMap _ (closed i)
  have hp (i : D) : IsPreconnected (f i) :=
    (connected i).image (mapAt owner motion b i) (mapAt owner motion b i).continuous.continuousOn
  exact (real_component f hc hp d hd).symm.trans (real_component f hc hp e he)

theorem contact_loc [Finite D] (closed : ∀ d, IsClosed (A d))
    (connected : ∀ d,IsPreconnected (A d)) {a c : Point A} (tag : a.level=c.level)
    (coord : position owner motion A a=position owner motion A c) :
    loc owner motion A a=loc owner motion A c := by
  obtain ⟨b,d,x,hx⟩ := a
  obtain ⟨b',e,y,hy⟩ := c
  change b=b' at tag
  subst b'
  have h := same_region owner motion A closed connected b
    (d:=d) (e:=e) (x:=mapAt owner motion b d x) ⟨x,hx,rfl⟩ ⟨y,hy,coord.symm⟩
  cases b
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact congrArg Sum.inr (Subtype.ext h)

inductive Move : Point A → Point A → Prop where
  | contact {a b : Point A} (tag : a.level=b.level)
      (coord : position owner motion A a=position owner motion A b) : Move a b
  | forward (d : D) (x : X) (hx : x∈A d) : Move ⟨false,d,x,hx⟩ ⟨true,d,x,hx⟩
  | back (d : D) (x : X) (hx : x∈A d) : Move ⟨true,d,x,hx⟩ ⟨false,d,x,hx⟩

variable {V E : Type*} {s t : E → V}
def stay {u v : V} (h : u=v) : Walk s t u v := h ▸ Walk.nil u
theorem stay_place {u v : V} (h : u=v) (i : E → I) (f : I → X ≃ᵢ X) (x : X) :
    (stay (s:=s) (t:=t) h).place i f x=x := by subst v; rfl

theorem append_place {u v w : V} (p : Walk s t u v) (q : Walk s t v w)
    (i : E → I) (f : I → X ≃ᵢ X) (x : X) :
    (p.append q).place i f x = q.place i f (p.place i f x) := by
  induction q with
  | nil => rfl
  | forward e _ ih => simp only [Walk.append,Walk.place,ih]
  | back e _ ih => simp only [Walk.append,Walk.place,ih]

abbrev W (a b : Point A) := Walk (left owner motion A) (right owner motion A)
  (loc owner motion A a) (loc owner motion A b)

/-- Read a real legal path without forgetting its actual starting point.
The proof never equates two equal owner *words* with different lifts. -/
theorem project [Finite D] (closed : ∀ d, IsClosed (A d)) (connected : ∀ d,IsPreconnected (A d))
    {a b : Point A} (path : ReflTransGen (Move owner motion A) a b) :
    ∃ w : W owner motion A a b,w.place owner motion (position owner motion A a)=position owner motion A b := by
  induction path with
  | refl => exact ⟨.nil _,rfl⟩
  | tail prev step ih =>
    obtain ⟨w,hw⟩ := ih
    cases step with
    | contact tag coords =>
      let eq := contact_loc owner motion A closed connected tag coords
      exact ⟨w.append (stay eq),(append_place _ _ _ _ _).trans ((stay_place eq _ _ _).trans (hw.trans coords))⟩
    | forward d x hx =>
      refine ⟨.forward d w,?_⟩
      exact congrArg (motion (owner d)) hw
    | back d x hx =>
      refine ⟨.back d w,?_⟩
      exact (congrArg (motion (owner d)).symm hw).trans ((motion (owner d)).symm_apply_apply x)

def saturation (seeds : Set (Point A)) : Set (Point A) :=
  {b | ∃ a∈seeds, ReflTransGen (Move owner motion A) a b}

/-- Actual finite marked residual data, as soon as the components that
contain seeds take the finite branch of the previously proved rank-one
dichotomy. Components not reached by a seed require no orbit assumption. -/
theorem finite_saturation [Finite D] (closed : ∀ d, IsClosed (A d))
    (connected : ∀ d,IsPreconnected (A d)) (S : Set (Point A)) (fs : S.Finite)
    (finite_paths : ∀ a∈S,∀ b d,
      (range (fun w : Walk (left owner motion A) (right owner motion A) (loc owner motion A a)
        (atLevel owner motion A b d) => w.place owner motion (position owner motion A a))).Finite) :
    (saturation owner motion A S).Finite := by
  classical
  letI : Fintype S := fs.fintype
  let B := ⋃ a : S, ⋃ b : Bool, ⋃ d : D, range
    (fun w : Walk (left owner motion A) (right owner motion A) (loc owner motion A a.val)
      (atLevel owner motion A b d) => w.place owner motion (position owner motion A a.val))
  have fb : B.Finite := finite_iUnion (fun a => finite_iUnion (fun b => finite_iUnion
    (fun d => finite_paths a.val a.property b d)))
  let code (p : Point A) := ((p.level,p.slot),position owner motion A p)
  have inj : Injective code := by
    rintro ⟨b,d,x,hx⟩ ⟨c,e,y,hy⟩ hh
    have pair := Prod.mk.inj hh
    obtain ⟨hbc,hde⟩ := Prod.mk.inj pair.1
    change b = c at hbc
    change d = e at hde
    subst c; subst e
    have xy : x = y := (mapAt owner motion b d).injective pair.2
    subst y; rfl
  apply ((finite_univ (α:=Bool×D)).prod fb).preimage inj.injOn |>.subset
  rintro p ⟨a,ha,path⟩
  obtain ⟨w,hw⟩ := project owner motion A closed connected path
  exact ⟨mem_univ _,mem_iUnion.mpr ⟨⟨a,ha⟩,mem_iUnion.mpr ⟨p.level,mem_iUnion.mpr ⟨p.slot,w,hw⟩⟩⟩⟩

#print axioms project
#print axioms finite_saturation
end RegularJordan.SlotMotion
