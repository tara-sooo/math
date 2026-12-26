import RegularJordan.ActualWings
import RegularJordan.ActualIncidence
import RegularJordan.Wings

/-! Equality of the two actual endpoint fibers of a numbered rectangle
implies that its entire original Jordan arc consists of real record
wings. This needs only connectedness and injectivity of its arc chart;
the wings need not have a common tangent at the meeting endpoint. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.MaterialWing
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open scoped Classical unitInterval
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

def occurrence (q : Rect.R d) (e : Bool) := Rect.matching d (q,e)
def actualWing (q : Rect.R d) (e : Bool) :=
  wing (occurrence q e).1 (occurrence q e).2
def fiber (q : Rect.R d) (e : Bool) : Fin 3 × Plane :=
  (q.1.1,(occurrence q e).1.coord (wholeTime (occurrence q e).1.1 (occurrence q e).2))

theorem wing_on (q : Rect.R d) (e : Bool) : actualWing q e⊆support d q.1 :=
  on_named ((Rect.actual (q,e)).choose_spec)
theorem fiber_in (q : Rect.R d) (e : Bool) : (fiber q e).2∈actualWing q e :=
  (trim_and_true _ _).2
theorem has_tip (q : Rect.R d) (e : Bool) : Rect.tip (q,e)∈actualWing q e := by
  have eq : (occurrence q e).1.coord (Flags.time (occurrence q e).1.1 (occurrence q e).2)
       = Rect.tip (q,e) := congrArg Prod.snd (Rect.actual (q,e)).choose_spec
  exact eq ▸ (trim_and_true (occurrence q e).1 (occurrence q e).2).1

theorem distinct_slots (q k : Rect.R d) (e f : Bool) (eq : fiber q e=fiber k f) : q=k := by
  obtain ⟨⟨i,j⟩,hi⟩ := q
  obtain ⟨⟨l,m⟩,hm⟩ := k
  have il : i=l := congrArg Prod.fst eq
  subst l
  have f₁ := wing_on (d:=d) ⟨⟨i,j⟩,hi⟩ e (fiber_in _ _)
  have f₂ := wing_on (d:=d) ⟨⟨i,m⟩,hm⟩ f (fiber_in _ _)
  have same := congrArg Prod.snd eq
  change (fiber (d:=d) ⟨⟨i,j⟩,hi⟩ e).2=(fiber (d:=d) ⟨⟨i,m⟩,hm⟩ f).2 at same
  rw [same] at f₁
  have jm : j=m := by
    by_contra ne
    exact disjoint_left.mp ((parts d i).apart j m ne) f₁ f₂
  cases jm; rfl

theorem exhaust_arc (g : Arc) {S : Set Plane} (sub : S⊆g.carrier) (hc : IsPreconnected S)
    (first : g.start∈S) (last : g.finish∈S) : g.carrier⊆S := by
  have hpre : IsPreconnected (g.point ⁻¹' S) :=
    hc.preimage_of_isClosedMap g.injective g.continuous.isClosedMap sub
  have start : (0 : ↥I)∈g.point ⁻¹' S := first
  have stop : (1 : ↥I)∈g.point ⁻¹' S := last
  rintro _ ⟨t,rfl⟩
  exact hpre.Icc_subset start stop ⟨unitInterval.nonneg',unitInterval.le_one'⟩

theorem meeting_covers (q : Rect.R d) (eq : fiber q false=fiber q true) :
    support d q.1=actualWing q false ∪ actualWing q true := by
  let U := actualWing q false ∪ actualWing q true
  have sub : U⊆support d q.1 := union_subset (wing_on q false) (wing_on q true)
  have point : ((actualWing q false) ∩ (actualWing q true)).Nonempty :=
    ⟨(fiber q false).2,fiber_in _ _,(congrArg Prod.snd eq).symm ▸ fiber_in q true⟩
  have conn : IsPreconnected U := IsPreconnected.union' point (joined _ _).isPreconnected (joined _ _).isPreconnected
  apply Subset.antisymm _ sub
  rw [(Rect.spec q).1]
  exact exhaust_arc (Rect.arc q) (sub.trans (Rect.spec q).1.le) conn
    (Or.inl (has_tip q false)) (Or.inr (has_tip q true))

/-- The parity conclusion of rank one, restricted to this actual
component, leaves no point outside its two wings on any of its cut
owner rectangles. Whole cylinders are deliberately not assumed absent. -/
theorem even_covers (p : Pieces d) [Fintype (Rect.Selected p)]
    (even : ∀ z : Fin 3 × Plane, Even (∑ q : Rect.Selected p,
      ((if fiber q.val false=z then 1 else 0 : ℤ)+(if fiber q.val true=z then 1 else 0))))
    (q : Rect.Selected p) : support d q.val.val=actualWing q.val false ∪ actualWing q.val true := by
  apply meeting_covers
  exact Wings.both_sides_meet (fun j : Rect.Selected p => fiber j.val)
    (fun _ _ _ _ eq => Subtype.ext (distinct_slots _ _ _ _ eq)) even q

#print axioms distinct_slots
#print axioms meeting_covers
#print axioms even_covers
end RegularJordan.ActualSlots.MaterialWing
