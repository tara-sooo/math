import RegularJordan.PolySync
import CurvedDudeney.Beta.RoundTwoFinite
import CurvedDudeney.Alpha.RoundTwoImpl

/-!
# Global extraction of coherent representatives for the finite matched arcs

Rather than enumerating all return words, take actual congruence orbits
of the observed arcs. All rigid identifications are then handled at once.
Split at an equivariant interior point and direct both halves from the
old endpoint to the new one. Every old rigid identification respects the
two new half-arcs. For the ordered halves, the same construction with a
fixed start gives canonical coherent transports of arbitrary replacements
provided the straight classes are kept literal.
-/

noncomputable section
open Set CurvedDudeney CurvedDudeney.Gamma

namespace CurvedJ3.PolyReplace

def ArcRelation (pin : Bool) (a b : Arc) : Prop :=
  ∃ g : Plane ≃ᵢ Plane, g '' a.carrier = b.carrier ∧ (pin = true → g a.start = b.start)

def arcSetoid {E : Type*} (A : E → Arc) (pin : Bool) : Setoid E where
  r e f := ArcRelation pin (A e) (A f)
  iseqv := {
    refl := fun e => ⟨IsometryEquiv.refl Plane,by change id '' _ = _; exact image_id _,fun _ => rfl⟩
    symm := by
      rintro e f ⟨g,h,g0⟩
      refine ⟨g.symm,?_,?_⟩
      · rw [← h,image_image]; simp
      · intro hp; rw [← g0 hp]; simp
    trans := by
      rintro e f h ⟨g1,h1,h01⟩ ⟨g2,h2,h02⟩
      refine ⟨g1.trans g2,?_,fun hp => (congrArg g2 (h01 hp)).trans (h02 hp)⟩
      change (fun x => g2 (g1 x)) '' _ = _
      rw [← image_image,h1,h2] }

def rep {E : Type*} (A : E → Arc) (pin : Bool) (e : E) : E :=
  (Quotient.mk (arcSetoid A pin) e).out

theorem rep_rel {E : Type*} (A : E → Arc) (pin : Bool) (e : E) :
    ArcRelation pin (A (rep A pin e)) (A e) :=
  @Quotient.exact _ (arcSetoid A pin) _ _ (Quotient.out_eq _)

def move {E : Type*} (A : E → Arc) (pin : Bool) (e : E) : Plane ≃ᵢ Plane :=
  (rep_rel A pin e).choose

theorem move_spec {E : Type*} (A : E → Arc) (pin : Bool) (e : E) :
    move A pin e '' (A (rep A pin e)).carrier = (A e).carrier ∧
    (pin = true → move A pin e (A (rep A pin e)).start = (A e).start) :=
  (rep_rel A pin e).choose_spec

theorem rep_eq {E : Type*} (A : E → Arc) {pin : Bool} {e f : E}
    (h : ArcRelation pin (A e) (A f)) : rep A pin e = rep A pin f :=
  congrArg Quotient.out (@Quotient.sound _ (arcSetoid A pin) e f h)

/-- The common stabilizer marker of a representative has the same actual
image under any two rigid motions with the same arc image. -/
theorem common_orbit_marker (a : Arc) :
    ∃ t : ArcParam, ⊥ < t ∧ t < ⊤ ∧
      ∀ f g : Plane ≃ᵢ Plane, f '' a.carrier = g '' a.carrier →
      f (a.point t) = g (a.point t) := by
  obtain ⟨t,hlo,hhi,hfix⟩ := common_stabilizer_split a
  refine ⟨t,hlo,hhi,?_⟩
  intro f g h
  have hc : (f.trans g.symm) '' a.carrier = a.carrier := by
    change (fun x => g.symm (f x)) '' _ = _
    rw [← image_image,h,image_image]; simp
  have he := hfix (f.trans g.symm) hc
  change g.symm (f (a.point t)) = a.point t at he
  simpa only [IsometryEquiv.apply_symm_apply] using congrArg g he

/-- Extract one interior point per observed arc, simultaneously respected
by *every* congruence between any two in the family, not just by chosen
representative paths or by orientation-preserving maps. -/
theorem all_arc_markers {E : Type*} (A : E → Arc) :
    ∃ t : E → ArcParam, (∀ e, ⊥ < t e ∧ t e < ⊤) ∧
      ∀ e f (g : Plane ≃ᵢ Plane), g '' (A e).carrier = (A f).carrier →
        g ((A e).point (t e)) = (A f).point (t f) := by
  classical
  choose m hlo hhi huni using fun e => common_orbit_marker (A e)
  let t := fun e => arcParamMove (A (rep A false e)) (A e) (move A false e)
    (move_spec A false e).1 (m (rep A false e))
  have hactual (e : E) : (A e).point (t e) =
      move A false e ((A (rep A false e)).point (m (rep A false e))) :=
    arcParamMove_actual _ _ _ _ _
  refine ⟨t,?_,?_⟩
  · intro e
    rcases arcParamMove_orders _ _ _ (move_spec A false e).1 with ⟨h,_,_⟩ | ⟨h,_,_⟩
    · exact ⟨bot_le.trans_lt (h (hlo _)),(h (hhi _)).trans_le le_top⟩
    · exact ⟨bot_le.trans_lt (h (hhi _)),(h (hlo _)).trans_le le_top⟩
  · intro e f g hg
    have heq : rep A false e = rep A false f :=
      rep_eq A ⟨g,hg,by simp⟩
    rw [hactual e,hactual f,← heq]
    apply huni (rep A false e) ((move A false e).trans g) (move A false f)
    change (fun x => g (move A false e x)) '' _ = _
    rw [← image_image,(move_spec A false e).1,hg,heq,(move_spec A false f).1]

/-- The original endpoint at which a labeled half starts. -/
def oldPort (a : Arc) (b : Bool) : Plane := if b then a.finish else a.start

/-- Both halves are **directed toward the new marker**. Thus a congruence
which exchanges old endpoints still preserves the old/new distinction. -/
def half (a : Arc) (t : ArcParam) (hl : ⊥<t) (hr : t<⊤) (b : Bool) : Arc :=
  if b then Delta.reverseArc (Beta.intervalSubarc a t ⊤ hr) else
    Beta.intervalSubarc a ⊥ t hl

theorem half_start (a : Arc) (t : ArcParam) (hl : ⊥<t) (hr : t<⊤) (b : Bool) :
    (half a t hl hr b).start = oldPort a b := by
  cases b <;> simp only [half,oldPort,Bool.false_eq_true,if_false,if_true,
    Delta.reverseArc_start,Beta.intervalSubarc_start,Beta.intervalSubarc_finish] <;> rfl

theorem half_finish (a : Arc) (t : ArcParam) (hl : ⊥<t) (hr : t<⊤) (b : Bool) :
    (half a t hl hr b).finish = a.point t := by
  cases b <;> simp [half,Delta.reverseArc_finish,Beta.intervalSubarc_start,Beta.intervalSubarc_finish]

theorem half_covered (a : Arc) (t : ArcParam) (hl : ⊥<t) (hr : t<⊤) :
    (half a t hl hr false).carrier ∪ (half a t hl hr true).carrier = a.carrier := by
  simp only [half,Bool.false_eq_true,if_false,if_true,Delta.reverseArc_carrier,
    Beta.intervalSubarc_carrier]
  ext x
  constructor
  · rintro (⟨u,_,rfl⟩ | ⟨u,_,rfl⟩) <;> exact ⟨u,rfl⟩
  · rintro ⟨u,rfl⟩
    rcases le_total u t with h | h
    · exact Or.inl ⟨u,⟨bot_le,h⟩,rfl⟩
    · exact Or.inr ⟨u,⟨h,le_top⟩,rfl⟩

theorem half_subset (a : Arc) (t : ArcParam) (hl : ⊥<t) (hr : t<⊤) (b : Bool) :
    (half a t hl hr b).carrier ⊆ a.carrier := by
  rw [← half_covered a t hl hr]
  cases b
  · exact subset_union_left
  · exact subset_union_right

/-- Local-to-global half compatibility uses uniqueness of the subarc in
a Jordan arc with specified endpoints. No parameter speed, orientation
choice, or noncrossing proof is an extra matching hypothesis. -/
theorem half_moves {a b : Arc} {s t : ArcParam} {hs₀ : ⊥<s} {hs₁ : s<⊤}
    {ht₀ : ⊥<t} {ht₁ : t<⊤} {i j : Bool} (g : Plane ≃ᵢ Plane)
    (h : g '' a.carrier = b.carrier) (hmark : g (a.point s) = b.point t)
    (hport : g (oldPort a i) = oldPort b j) :
    g '' (half a s hs₀ hs₁ i).carrier = (half b t ht₀ ht₁ j).carrier := by
  let A := half a s hs₀ hs₁ i
  let B := half b t ht₀ ht₁ j
  have hm := Alpha.arcBetween_image g.toHomeomorph (Alpha.arc_upstream A)
  have h0 : g A.start=B.start := by rw [half_start,half_start]; exact hport
  have h1 : g A.finish=B.finish := by rw [half_finish,half_finish]; exact hmark
  change Schoenflies.IsArcBetween (g '' A.carrier) (g A.start) (g A.finish) at hm
  rw [h0,h1] at hm
  refine hm.eq_of_subset_arc (Alpha.arc_upstream B) (Alpha.arc_upstream b) ?_ (half_subset _ _ _ _ _)
  exact (image_mono (half_subset a s hs₀ hs₁ i)).trans h.subset

/-- Full-family half-splitting from the original arcs alone. -/
theorem all_arc_halves {E : Type*} (A : E → Arc) :
    ∃ H : E → Bool → Arc,
      (∀ e, (H e false).carrier ∪ (H e true).carrier = (A e).carrier) ∧
      (∀ e i, (H e i).start = oldPort (A e) i) ∧
      (∀ e, (H e false).finish = (H e true).finish ∧
        (H e false).finish ≠ (A e).start ∧ (H e false).finish ≠ (A e).finish) ∧
      ∀ e f (g : Plane ≃ᵢ Plane), g '' (A e).carrier = (A f).carrier →
        ∀ i, ∃ j, g '' (H e i).carrier = (H f j).carrier ∧ g (H e i).start=(H f j).start := by
  obtain ⟨t,ht,hg⟩ := all_arc_markers A
  let H := fun e => half (A e) (t e) (ht e).1 (ht e).2
  refine ⟨H,fun e => half_covered _ _ _ _,fun e i => half_start _ _ _ _ i,?_,?_⟩
  · intro e
    simp only [H,half_finish]
    refine ⟨True.intro,?_,?_⟩
    · intro he; exact (ht e).1.ne' ((A e).injective he)
    · intro he; exact (ht e).2.ne ((A e).injective he)
  · intro e f g him i
    have hp : ∃ j, g (oldPort (A e) i) = oldPort (A f) j := by
      rcases arcParamMove_orders _ _ g him with ⟨_,h0,h1⟩ | ⟨_,h0,h1⟩
      · cases i
        · exact ⟨false,h0⟩
        · exact ⟨true,h1⟩
      · cases i
        · exact ⟨true,h0⟩
        · exact ⟨false,h1⟩
    obtain ⟨j,hj⟩ := hp
    exact ⟨j,half_moves g him (hg e f g him) hj,by simp only [H,half_start]; exact hj⟩

/-- Final global synchronization: after choosing arbitrary replacement
sets for the oriented representative halves, freezing each straight
representative, every actual port-respecting rigid match is respected
exactly as a set. The representatives and their placement motions are
*derived* from the observed finite (in fact arbitrary) family. -/
theorem port_orbit_synchronization {E : Type*} (A : E → Arc)
    (B : E → Set Plane) (hfreeze : ∀ e, (A e).IsStraight → B e = (A e).carrier) :
    let placed := fun e => move A true e '' B (rep A true e)
    ∀ e f (g : Plane ≃ᵢ Plane), g '' (A e).carrier = (A f).carrier →
      g (A e).start=(A f).start → g '' placed e = placed f := by
  intro placed e f g h h0
  have hrep : rep A true e = rep A true f := rep_eq A ⟨g,h,fun _ => h0⟩
  have he := move_spec A true e
  have hf := move_spec A true f
  have hf' : move A true f '' (A (rep A true e)).carrier = (A f).carrier := by
    rw [hrep,hf.1]
  by_cases hline : (A (rep A true e)).IsStraight
  · change g '' (move A true e '' B (rep A true e)) = move A true f '' B (rep A true f)
    rw [← hrep,hfreeze _ hline,he.1,h,hf']
  · have hcomp : (move A true e).trans g = move A true f := by
      apply same_port_unique_motion (A (rep A true e)) hline
      · change (fun x => g (move A true e x)) '' _ = _
        rw [← image_image,he.1,h,hf']
      · change g (move A true e (A (rep A true e)).start) = _
        rw [he.2 rfl,h0,hrep,hf.2 rfl]
    change g '' (move A true e '' B (rep A true e)) = move A true f '' B (rep A true f)
    rw [image_image]
    change ((move A true e).trans g) '' _ = _
    rw [hcomp,hrep]

end CurvedJ3.PolyReplace

#print axioms CurvedJ3.PolyReplace.all_arc_halves
#print axioms CurvedJ3.PolyReplace.port_orbit_synchronization
