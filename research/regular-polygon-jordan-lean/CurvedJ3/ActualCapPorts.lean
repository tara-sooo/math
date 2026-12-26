import CurvedJ3.PhysicalFlags

/-! # The two actual cap attachments of each exterior route

The index remembers which end of the band is used even when both ends lie
on the same cap. All disjointness and coverage claims below are about the
physical cap, not about copies of the owner's circle.
-/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics.CapPort
open Set Function CurvedDudeney Reversal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

abbrev End (d : System D) := Band d × Bool

def stage (v : End d) : Fin (v.1.route.time+1) :=
  if v.2 then Fin.last _ else 0
def recAt : End d → Record d
  | (b,false) => b.1
  | (b,true) => partner d b.1
def tag (v : End d) : Bool := (v.1.route.chart (stage v)).1.1
def point (v : End d) : ℝ → Plane := v.1.route.point (stage v)
def code (v : End d) (t : ℝ) := v.1.route.iso (stage v) t
def Port (d : System D) (b : Bool) := {v : End d // tag v = b}

instance portFinite (d : System D) (b : Bool) : Finite (Port d b) :=
  Finite.of_injective _ Subtype.val_injective

theorem record_mem (v : End d) : v.1.1 = recAt v ∨ partner d v.1.1 = recAt v := by
  obtain ⟨w,t⟩ := v
  cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem record_bijective (d : System D) : Bijective (recAt (d := d)) := by
  constructor
  · rintro ⟨A,b⟩ ⟨C,c⟩ he
    have eq : A = C := (exactly_one_band d (recAt (A,b))).unique
      (record_mem (A,b)) (by rw [he]; exact record_mem (C,c))
    subst C
    cases b <;> cases c
    · rfl
    · exact (partner_free d A.1 he.symm).elim
    · exact (partner_free d A.1 he).elim
    · rfl
  · intro A
    obtain ⟨B,hB,_⟩ := exactly_one_band d A
    rcases hB with h|h
    · exact ⟨(B,false),h⟩
    · exact ⟨(B,true),h⟩

theorem code_image (v : End d) : code v '' v.1.1.1 = (recAt v).1 := by
  obtain ⟨w,e⟩ := v
  cases e
  · change w.route.iso 0 '' w.1.1 = w.1.1
    have h : EqOn (w.route.iso 0) id w.1.1 := (w.route.eval 0).symm
    rw [h.image_eq,image_id]
  · exact w.route.partner_image

/-- The recorded endpoint at the actual rim for each regular parameter,
including a genuine visit to the same strip at that parameter. -/
theorem state (v : End d) {t : ℝ} (ht : t ∈ v.1.1.1) :
    ∃ u : State d, encode d u = code v t ∧ u.1.1 = tag v ∧ u.1.2.2 = point v t ∧
      u ∈ exterior d ∧ v.1.crosses t u := by
  obtain ⟨u,hu,_,hb,_,hp⟩ := v.1.route.lifting (stage v) ht
  have ec : encode d u = code v t := hu.trans (v.1.route.eval (stage v) ht)
  have mem : code v t ∈ (recAt v).1 := (code_image v).le ⟨t,ht,rfl⟩
  have good' : encode d u ∈ good d := by
    obtain ⟨x,_,h⟩ := (recAt v).2
    exact ec ▸ connectedComponentIn_subset _ _ (h.ge mem)
  have ue : u ∈ exterior d := (encode_E d u).mp good'.1
  refine ⟨u,ec,hb,hp,ue,?_⟩
  obtain ⟨w,e⟩ := v
  have h := w.route.first t ht
  obtain ⟨x,_,ex⟩ := h.1
  have iter (k : ℕ) : encode d ((F d)^[k] x) = (realF d)^[k] t := by
    rw [← Conjugacy.iterates (encode d) (realF_encode d),ex]
  cases e
  · have eq : u = x := encode_injective d (hu.trans ex.symm)
    subst u
    exact w.at_step ht ex (i := 0) w.route.positive
  · let k := w.route.time - 1
    have pos := w.route.positive
    have hk : k < w.route.time := by dsimp [k]; omega
    have hs : k.succ = w.route.time := by dsimp [k]; omega
    have e' : F d ((F d)^[k] x) = u := by
      rw [← iterate_succ_apply' (F d) k x,hs]
      exact encode_injective d ((iter _).trans hu.symm)
    have fixed := (fixed_iff_terminal d u).mpr (Or.inl ue)
    have ca : congruence d ((F d)^[k] x) = u := (seam_involutive d).injective (e'.trans fixed.symm)
    rw [← ca,w.crosses_congr]
    exact w.at_step ht ex hk

/-- In a cap a through state has a unique owner; a multi-owner true root
cannot be the interior of any closed middle. -/
theorem exterior_injective {u v : State d} (hu : u ∈ exterior d)
    (ht : u.1.1 = v.1.1) (he : u.1.2.2 = v.1.2.2) : u = v := by
  let H := partition D u.1.1
  have hi := (H.closed u.1.2.1).closure_eq.le (frontier_subset_closure (state_frontier d u))
  have hj : u.1.2.2 ∈ piece D u.1.1 v.1.2.1 := by
    rw [he,ht]
    exact ((partition D _).closed _).closure_eq.le (frontier_subset_closure (state_frontier d v))
  have e : u.1.2.1 = v.1.2.1 := by
    by_contra hn
    apply disjoint_left.mp (terminal_disjoint d) hu
    change u.1.2.2 ∈ Physical.sites (d.cuts u.1.1)
    exact Finset.mem_union_left _
      ((Physical.mem_rimSites H (d.cuts _) _).mpr ⟨hu,Physical.two_le_owners hn hi hj⟩)
  exact Subtype.ext (Prod.ext ht (Prod.ext e he))

theorem identify {v w : End d} {s t : ℝ} (hs : s ∈ v.1.1.1) (ht : t ∈ w.1.1.1)
    (hc : tag v = tag w) (he : point v s = point w t) : v=w ∧ s=t := by
  obtain ⟨u,eu,bu,xu,ex,_⟩ := state v hs
  obtain ⟨a,ea,ba,xa,_,_⟩ := state w ht
  have eq := exterior_injective ex (bu.trans (hc.trans ba.symm)) (xu.trans (he.trans xa.symm))
  have codes : code v s = code w t := eu.symm.trans ((congrArg (encode d) eq).trans ea)
  have h₁ := (code_image v).le ⟨s,hs,rfl⟩
  have h₂ := (code_image w).le ⟨t,ht,rfl⟩
  have vw := (record_bijective d).injective (Record.ext_at h₁ (codes ▸ h₂))
  subst w
  exact ⟨rfl,(v.1.route.point_isometry (stage v)).injective he⟩

theorem in_rim (v : End d) {t : ℝ} (ht : t ∈ v.1.1.1) :
    point v t ∈ frontier (host X Y (tag v)) := by
  obtain ⟨u,_,hb,hp,h,_⟩ := state v ht
  change u.1.2.2 ∈ frontier (host X Y u.1.1) at h
  rwa [hb,hp] at h

/-- Every exterior sighting of an actual middle is at the start or at
the termination of its band, never at a strict intermediate time. -/
theorem only_ends (B : Band d) {t : ℝ} (ht : t ∈ B.1.1) {u : State d}
    (hu : u ∈ exterior d) (hh : B.crosses t u) :
    ∃ e : Bool, tag (B,e) = u.1.1 ∧ point (B,e) t = u.1.2.2 := by
  obtain ⟨j,hj⟩ := hh
  let Z : Visit d := ⟨B,j⟩
  obtain ⟨x,y,hx,ex,_,hv⟩ := Z.actual ht
  change First (F d) (exterior d) (singular d) B.route.time x y at hx
  have base (v : End d) (hvB : v.1 = B) {a : State d}
      (h : encode d a = (realF d)^[(stage v).val] t) : tag v = a.1.1 ∧ point v t = a.1.2.2 := by
    obtain ⟨p,ep,_,bp,_,xp⟩ := v.1.route.lifting (stage v) (hvB ▸ ht)
    have hp := encode_injective d (ep.trans h.symm)
    subst p
    exact ⟨bp.symm,xp.symm⟩
  rcases (fiber_iff d _ _).mp (hv.trans hj.symm) with he|he
  · change (F d)^[j.val] x = u at he
    have zero : j.val=0 := by
      by_contra hn
      exact hx.2.2.2.2 j.val (Nat.pos_of_ne_zero hn) j.isLt (Or.inl (he ▸ hu))
    have eq : x=u := by simpa [zero] using he
    exact ⟨false,base (B,false) rfl (eq ▸ ex)⟩
  · change congruence d ((F d)^[j.val] x) = u at he
    have next : (F d)^[j.val+1] x = u := by
      rw [iterate_succ_apply']
      exact (congrArg (seam d) he).trans ((fixed_iff_terminal d u).mpr (Or.inl hu))
    have last : j.val+1 = B.route.time := by
      by_contra hn
      exact hx.2.2.2.2 _ (by omega) (lt_of_le_of_ne j.isLt hn) (Or.inl (next ▸ hu))
    have eq : (F d)^[B.route.time] x = u := last ▸ next
    refine ⟨true,base (B,true) rfl ?_⟩
    rw [← eq,← Conjugacy.iterates (encode d) (realF_encode d),ex]
    rfl

def left (v : End d) := point v v.1.lo
def right (v : End d) := point v v.1.hi
def middle (v : End d) := point v '' Icc v.1.lo v.1.hi

theorem point_segment (v : End d) {l r : ℝ} (hlr : l ≤ r) :
    point v '' Icc l r = segment ℝ (point v l) (point v r) := by
  let j := stage v
  let c := v.1.route.chart j
  let f := (v.1.route.iso j).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  let h := (AffineEquiv.constVAdd ℝ ℝ (-(packing d).off c)).toAffineMap
  let L : ℝ →ᵃ[ℝ] Plane := c.axis.comp (h.comp f)
  have he : point v = ⇑L := by
    funext t
    change c.axis (v.1.route.iso j t - (packing d).off c) =
      c.axis (-(packing d).off c + v.1.route.iso j t)
    rw [sub_eq_add_neg,add_comm]
  rw [he,← segment_eq_Icc hlr,image_segment]

theorem family (d : System D) (b : Bool) :
    (∀ v : Port d b, Schoenflies.IsArcBetween (middle v.1) (left v.1) (right v.1)) ∧
    (∀ v : Port d b, left v.1 ≠ right v.1) ∧
    (∀ v : Port d b, middle v.1 ⊆ frontier (host X Y b)) ∧
    (∀ v w : Port d b, v≠w → Disjoint (middle v.1) (middle w.1)) := by
  have ne (v : Port d b) : left v.1 ≠ right v.1 :=
    (v.1.1.route.point_isometry _).injective.ne v.1.1.trim.1.ne
  refine ⟨fun v => ?_,ne,?_,?_⟩
  · rw [middle,point_segment v.1 v.1.1.trim.1.le]
    exact Schoenflies.isArcBetween_segment (ne v)
  · rintro v _ ⟨t,ht,rfl⟩
    have hh := in_rim v.1 (v.1.1.trim.2 ht)
    rw [v.2] at hh
    exact hh
  · intro v w hn
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    exact hn (Subtype.ext (identify (v.1.1.trim.2 hs) (w.1.1.trim.2 ht) (v.2.trans w.2.symm) he.symm).1)

#print axioms record_bijective
#print axioms only_ends
#print axioms family
end RegularPolygonJordan.Dynamics.CapPort
