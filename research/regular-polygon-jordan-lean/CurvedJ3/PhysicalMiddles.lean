import CurvedJ3.PhysicalBandRecords

/-!
# The actual strips removed from each material circle (CORE-J3 §§2–3)

Use one orientation per matched pair. A visit counts a congruence step,
not an arrival at the last cap. No compatibility choices for opposite
trims are needed: one closed interval is carried along the entire route.
-/

set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set Function CurvedDudeney Reversal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

theorem Record.component (A : Record d) {x : ℝ} (hx : x ∈ A.1) :
    connectedComponentIn (good d) x = A.1 := by
  obtain ⟨y,_,hy⟩ := A.2
  exact (connectedComponentIn_eq (hy.ge hx)).symm.trans hy

theorem Record.ext_at {A B : Record d} {t : ℝ} (h : t ∈ A.1) (k : t ∈ B.1) : A = B :=
  Subtype.ext ((A.component h).symm.trans (B.component k))

theorem Route.partner_image {A : Record d} (R : Route d A.1) :
    R.iso (Fin.last R.time) '' A.1 = (partner d A).1 := by
  obtain ⟨_,g,hg,eq⟩ := paired_partner d A
  have he : EqOn (R.iso (Fin.last R.time)) g A.1 :=
    fun x hx => (Return.first_unique (R.first x hx) (hg x hx)).2
  exact he.image_eq.trans eq

/-- No choice of representative can make two different bands start
at the same record, or make one start where another ends. -/
theorem Band.not_partner (b c : Band d) : partner d b.1 ≠ c.1 := by
  intro h
  have eq : b = c := (exactly_one_band d c.1).unique (Or.inr h) (Or.inl rfl)
  subst c
  exact partner_free d _ h

def Band.route (b : Band d) := Classical.choice (route_on_record d b.1)

def Visit (d : System D) := Σ b : Band d, Fin b.route.time

instance visitsFinite (d : System D) : Finite (Visit d) := by
  unfold Visit
  infer_instance

/-- Pull the pre-step point back to the material's source circle. -/
def pull (D : Dissection X Y 3) : Bool → Fin 3 → Plane ≃ᵢ Plane
  | false,_ => IsometryEquiv.refl Plane
  | true,i => (D.motion i).symm

theorem intrinsic_formula (u : State d) :
    intrinsic d u = (u.1.2.1, pull D u.1.1 u.1.2.1 u.1.2.2) := by
  obtain ⟨⟨b,i,x⟩,_⟩ := u
  cases b <;> rfl

theorem intrinsic_frontier (u : State d) :
    (intrinsic d u).2 ∈ frontier (D.pieces (intrinsic d u).1) := by
  obtain ⟨⟨b,i,x⟩,h⟩ := u
  cases b
  · exact state_frontier d ⟨(false,i,x),h⟩
  · exact state_frontier d (congruence d ⟨(true,i,x),h⟩)

namespace Visit

def chart (v : Visit d) := v.1.route.chart v.2.castSucc
def owner (v : Visit d) : Fin 3 := v.chart.1.2.1
def tag (v : Visit d) : Bool := v.chart.1.1
def coord (v : Visit d) : ℝ → Plane :=
  pull D v.tag v.owner ∘ v.1.route.point v.2.castSucc

theorem unit_speed (v : Visit d) : Isometry v.coord :=
  (pull D v.tag v.owner).isometry.comp (v.1.route.point_isometry v.2.castSucc)

/-- The physical path, including its two cap coordinates, represented
in the original state system. No use is made of an extension of the
transition function at exceptional coordinates. -/
theorem actual (v : Visit d) {t : ℝ} (ht : t ∈ v.1.1.1) :
    ∃ x y : State d, First (F d) (exterior d) (singular d) v.1.route.time x y ∧
      encode d x = t ∧ encode d y ∈ (partner d v.1.1).1 ∧
      intrinsic d ((F d)^[v.2.val] x) = (v.owner,v.coord t) := by
  let R := v.1.route
  have hf := R.first t ht
  obtain ⟨x,_,ex⟩ := hf.1
  obtain ⟨y,_,ey⟩ := hf.2.1
  have hfirst : First (F d) (exterior d) (singular d) R.time x y := by
    apply (Conjugacy.first_iff (encode d) (encode_injective d) (realF_encode d)).mp
    rw [ex,ey]
    exact hf
  refine ⟨x,y,hfirst,ex,(Route.partner_image (A := v.1.1) R).le ⟨t,ht,ey.symm⟩,?_⟩
  obtain ⟨u,hu,_,hb,hi,hp⟩ := R.lifting v.2.castSucc ht
  have eu : (F d)^[v.2.val] x = u := by
    apply encode_injective d
    rw [← Conjugacy.iterates (encode d) (realF_encode d),ex,hu]
    rfl
  rw [eu,intrinsic_formula,hb,hi,hp]
  rfl

theorem on_owner (v : Visit d) {t : ℝ} (ht : t ∈ v.1.1.1) :
    v.coord t ∈ frontier (D.pieces v.owner) := by
  obtain ⟨x,_,_,_,_,he⟩ := v.actual ht
  have h := intrinsic_frontier ((F d)^[v.2.val] x)
  rw [he] at h
  exact h

/-- Full open visits are injectively indexed on each intrinsic owner.
This also separates two different visits to the very same piece. -/
theorem identify (v w : Visit d) {s t : ℝ} (hs : s ∈ v.1.1.1) (ht : t ∈ w.1.1.1)
    (h : (v.owner,v.coord s) = (w.owner,w.coord t)) : v = w ∧ s = t := by
  obtain ⟨x,y,hx,ex,ey,hv⟩ := v.actual hs
  obtain ⟨p,q,hp,ep,_,hw⟩ := w.actual ht
  rcases regular_fiber_identification d hx hp v.2.isLt w.2.isLt
    (hv.trans (h.trans hw.symm)) with ⟨hi,rfl⟩ | ⟨_,rfl⟩
  · have he := ex.symm.trans ep
    have eq : v.1 = w.1 := Subtype.ext (Record.ext_at hs (he.symm ▸ ht))
    refine ⟨?_,he⟩
    obtain ⟨b,i⟩ := v
    obtain ⟨c,j⟩ := w
    change b = c at eq
    subst c
    have e : i = j := Fin.ext hi
    subst j
    rfl
  · exact (v.1.not_partner w.1 (Record.ext_at ey (ep.symm ▸ ht))).elim

/-- In particular a visit is straight in material coordinates, including
both limits. Use affine maps explicitly, without differentiating the arc. -/
theorem image_interval (v : Visit d) {a b : ℝ} (hab : a ≤ b) :
    v.coord '' Icc a b = segment ℝ (v.coord a) (v.coord b) := by
  let g := (pull D v.tag v.owner).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  let f := (v.1.route.iso v.2.castSucc).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  let shift := (AffineEquiv.constVAdd ℝ ℝ (-(packing d).off v.chart)).toAffineMap
  let L : ℝ →ᵃ[ℝ] Plane := g.comp (v.chart.axis.comp (shift.comp f))
  have he : v.coord = ⇑L := by
    funext t
    change g (v.chart.axis (f t - (packing d).off v.chart)) =
      g (v.chart.axis (-(packing d).off v.chart + f t))
    rw [sub_eq_add_neg,add_comm (f t)]
  rw [he,← segment_eq_Icc hab,image_segment]

end Visit

namespace Band

def lo (b : Band d) : ℝ := (middle_thirds b.1).choose
def hi (b : Band d) : ℝ := (middle_thirds b.1).choose_spec.choose
theorem trim (b : Band d) : b.lo < b.hi ∧ Icc b.lo b.hi ⊆ b.1.1 :=
  (middle_thirds b.1).choose_spec.choose_spec

end Band

namespace Visit

def left (v : Visit d) := v.coord v.1.lo
def right (v : Visit d) := v.coord v.1.hi
def middle (v : Visit d) := v.coord '' Icc v.1.lo v.1.hi

theorem proper (v : Visit d) : v.left ≠ v.right :=
  v.unit_speed.injective.ne v.1.trim.1.ne

theorem straight (v : Visit d) : v.middle = segment ℝ v.left v.right :=
  v.image_interval v.1.trim.1.le

theorem arc (v : Visit d) : Schoenflies.IsArcBetween v.middle v.left v.right := by
  rw [v.straight]
  exact Schoenflies.isArcBetween_segment v.proper

theorem subset_owner (v : Visit d) : v.middle ⊆ frontier (D.pieces v.owner) := by
  rintro _ ⟨t,ht,rfl⟩
  exact v.on_owner (v.1.trim.2 ht)

theorem apart (v w : Visit d) (same : v.owner = w.owner) (ne : v ≠ w) :
    Disjoint v.middle w.middle := by
  apply disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  exact ne (v.identify w (v.1.trim.2 hs) (w.1.trim.2 ht) (Prod.ext same he.symm)).1

def onPiece (d : System D) (i : Fin 3) := {v : Visit d // v.owner = i}
instance onPieceFinite (d : System D) (i : Fin 3) : Finite (onPiece d i) :=
  Finite.of_injective _ Subtype.val_injective

/-- The inputs to the marked-circle subdivision, for each true owner.
An empty index type represents an uncut circle. -/
theorem family (d : System D) (i : Fin 3) :
    (∀ v : onPiece d i, Schoenflies.IsArcBetween v.1.middle v.1.left v.1.right) ∧
    (∀ v : onPiece d i, v.1.left ≠ v.1.right) ∧
    (∀ v : onPiece d i, v.1.middle ⊆ frontier (D.pieces i)) ∧
    (∀ v w : onPiece d i, v ≠ w → Disjoint v.1.middle w.1.middle) := by
  refine ⟨fun v => v.1.arc,fun v => v.1.proper,?_,?_⟩
  · intro v
    exact v.1.subset_owner.trans (congrArg (fun j => frontier (D.pieces j)) v.2).le
  · intro v w h
    exact v.1.apart w.1 (v.2.trans w.2.symm) (fun e => h (Subtype.ext e))

#print axioms identify
#print axioms straight
#print axioms family

end Visit
end RegularPolygonJordan.Dynamics
