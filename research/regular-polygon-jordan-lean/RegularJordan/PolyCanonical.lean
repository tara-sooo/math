import RegularJordan.PolyOrbit
import RegularJordan.PolyRedraw

/-!
# Canonical placements from an actual family of marked geometric arcs

No class representatives, placement maps, parameter speeds, or fitted
vertex lists have to be supplied. Build them from actual congruences
of the original arcs with a marked start. The resulting polygonal
supports respect *every* start-preserving rigid match of the original
arcs, including coincidences and reflections not chosen in advance.
-/
noncomputable section
open Set Metric CurvedDudeney unitInterval
namespace CurvedJ3.PolyReplace

/-- Upstream's elementary real-interval presentation of an original
arc; it keeps the two points of the `Arc` structure as endpoints. -/
def realParam (a : Arc) : ℝ → Plane := (Alpha.arc_upstream a).choose
theorem realParam_spec (a : Arc) :
    ContinuousOn (realParam a) I ∧ InjOn (realParam a) I ∧
    realParam a '' I=a.carrier ∧ realParam a 0=a.start ∧ realParam a 1=a.finish :=
  (Alpha.arc_upstream a).choose_spec

theorem move_ends {E : Type*} (A : E → Arc) (e : E) :
    move A true e (A (rep A true e)).start = (A e).start ∧
    move A true e (A (rep A true e)).finish = (A e).finish := by
  have h := move_spec A true e
  refine ⟨h.2 rfl,?_⟩
  rcases arcParamMove_orders _ _ _ h.1 with ⟨_,_,ht⟩ | ⟨_,h0,_⟩
  · exact ht
  · exact (Alpha.arc_start_ne_finish _ ((h.2 rfl).symm.trans h0)).elim

/-- The embedding test supplied by the old **actual geometric edge set**. -/
def EmbeddedArcs {E : Type*} (A : E→Arc) (tag : E→Bool) : Prop :=
  ∀ e f, e≠f → tag e=tag f → ∀ x ∈ (A e).carrier, x∈(A f).carrier →
    (x=(A e).start ∨ x=(A e).finish) ∧ (x=(A f).start ∨ x=(A f).finish)

def canonDrawing {E : Type*} (A : E → Arc) (tag : E→Bool) (hcross : EmbeddedArcs A tag) :
    OldDrawing E E where
  arc e := realParam (A e)
  continuous e := (realParam_spec _).1
  injective e := (realParam_spec _).2.1
  cls := rep A true
  place := move A true
  tag := tag
  cross := by
    intro e f hne hg s hs t ht heq
    let atP (e : E) (t : ℝ) := move A true e (realParam (A (rep A true e)) t)
    have atmem (i : E) (r : ℝ) (hr : r∈I) : atP i r∈(A i).carrier := by
      rw [← (move_spec A true i).1,← (realParam_spec _).2.2.1]
      exact ⟨_,⟨r,hr,rfl⟩,rfl⟩
    have reflected (i : E) (r : ℝ) (hr : r∈I)
        (hend : atP i r=(A i).start ∨ atP i r=(A i).finish) : r=0 ∨ r=1 := by
      rcases hend with h | h
      · apply Or.inl
        apply (realParam_spec _).2.1 hr Schoenflies.zero_mem_I
        apply (move A true i).injective
        exact h.trans (((move_ends A i).1).symm.trans
          (congrArg (move A true i) ((realParam_spec _).2.2.2.1).symm))
      · apply Or.inr
        apply (realParam_spec _).2.1 hr Schoenflies.one_mem_I
        apply (move A true i).injective
        exact h.trans (((move_ends A i).2).symm.trans
          (congrArg (move A true i) ((realParam_spec _).2.2.2.2).symm))
    have eq : atP e s=atP f t := heq
    have hpair := hcross e f hne hg (atP e s) (atmem e s hs) (eq ▸ atmem f t ht)
    exact ⟨reflected e s hs hpair.1,reflected f t ht (eq ▸ hpair.2)⟩

theorem canon_old {E : Type*} (A : E→Arc) (tag : E→Bool) (h : EmbeddedArcs A tag) (e : E) :
    (canonDrawing A tag h).old e=(A e).carrier := by
  change move A true e '' (realParam (A (rep A true e)) '' I) = _
  rw [(realParam_spec _).2.2.1,(move_spec _ _ _).1]

theorem canon_center {E : Type*} (A : E→Arc) (tag : E→Bool) (h : EmbeddedArcs A tag) (e : E) (i : Bool) :
    (canonDrawing A tag h).center e i=oldPort (A e) i := by
  cases i with
  | false => exact (congrArg (move A true e) (realParam_spec _).2.2.2.1).trans (move_ends A e).1
  | true => exact (congrArg (move A true e) (realParam_spec _).2.2.2.2).trans (move_ends A e).2

/-- Entire open-edge supports are transported, without any assumption
on the parameter order of an externally supplied old congruence. -/
theorem canon_open_mem {E : Type*} (A : E→Arc) (e : E) :
    move A true e '' (realParam (A (rep A true e)) '' Ioo (0:ℝ) 1) ⊆
      (A e).carrier \ {(A e).start,(A e).finish} := by
  rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
  have ht : s∈I := ⟨hs.1.le,hs.2.le⟩
  have hi := (realParam_spec (A (rep A true e))).2.1
  have p0 := (realParam_spec (A (rep A true e))).2.2.2.1
  have p1 := (realParam_spec (A (rep A true e))).2.2.2.2
  constructor
  · rw [← (move_spec A true e).1,← (realParam_spec _).2.2.1]
    exact ⟨_,⟨s,ht,rfl⟩,rfl⟩
  · rintro (he|he)
    · exact hs.1.ne' (hi ht Schoenflies.zero_mem_I ((move A true e).injective
        (he.trans ((move_ends A e).1.symm.trans (congrArg (move A true e) p0.symm)))))
    · exact hs.2.ne (hi ht Schoenflies.one_mem_I ((move A true e).injective
        (he.trans ((move_ends A e).2.symm.trans (congrArg (move A true e) p1.symm)))))

/-- Normalized placement, actual one-per-representative construction,
and *all* original marked isometries synchronized in one conclusion.
The new supports are concrete finite polylines, not assumed polygonal
certificates. Distinct physical edges meet only at the actual shared
old endpoint coordinates. -/
theorem redraw_marked_actual_arcs {E : Type*} [Finite E] (A : E→Arc) (tag : E→Bool)
    (h : EmbeddedArcs A tag) (U W : E→Set Plane) (hU : ∀ e, IsOpen (U e))
    (hW : ∀ e, IsOpen (W e)) (hu : ∀ e, (A e).carrier ⊆ U e)
    (hw : ∀ e, (A e).carrier \ {(A e).start,(A e).finish} ⊆ W e) :
    ∃ B : E→Set Plane,
      (∀ e, (∃ l : List Plane, B e=Schoenflies.poly l) ∧
        Schoenflies.IsArcBetween (B e) (A e).start (A e).finish ∧ B e ⊆ U e) ∧
      (∀ e f, e≠f → tag e=tag f → ∀ z∈B e, z∈B f →
        ∃ i j, z=oldPort (A e) i ∧ z=oldPort (A f) j) ∧
      (∀ e f (g : Plane ≃ᵢ Plane), g '' (A e).carrier=(A f).carrier →
        g (A e).start=(A f).start → g '' B e=B f) ∧
      (∀ e, (A e).IsStraight → B e=(A e).carrier) ∧
      (∀ e (H : Set Plane), Convex ℝ H → (A e).carrier ⊆ H →
        (W e ⊆ H) → B e ⊆ H) := by
  let D := canonDrawing A tag h
  obtain ⟨l,hl,hb⟩ := D.redraw U W hU hW (fun e => (canon_old A tag h e) ▸ hu e)
    (fun e => (canon_open_mem A e).trans (hw e))
  let B e := move A true e '' Schoenflies.poly (l (rep A true e))
  have frozen (c : E) (hs : (A c).IsStraight) : Schoenflies.poly (l c)=(A c).carrier := by
    have hh : realParam (A c) '' I=segment ℝ (realParam (A c) 0) (realParam (A c) 1) := by
      rw [(realParam_spec _).2.2.1,(realParam_spec _).2.2.2.1,(realParam_spec _).2.2.2.2]
      exact hs
    exact ((hl c).2.2 hh).trans (realParam_spec _).2.2.1
  refine ⟨B,?_,?_,port_orbit_synchronization A (fun c => Schoenflies.poly (l c)) frozen,?_,?_⟩
  · intro e
    have harc := Alpha.arcBetween_image (move A true e).toHomeomorph ((hl (rep A true e)).2.1)
    change Schoenflies.IsArcBetween (B e) (move A true e (realParam (A (rep A true e)) 0))
      (move A true e (realParam (A (rep A true e)) 1)) at harc
    rw [(realParam_spec _).2.2.2.1,(realParam_spec _).2.2.2.2,(move_ends _ _).1,
      (move_ends _ _).2] at harc
    exact ⟨⟨_,moved_poly _ _⟩,harc,hb.1 e⟩
  · intro e f he hf z hz hz'
    obtain ⟨i,j,hi,hj⟩ := hb.2.1 e f he hf z hz hz'
    exact ⟨i,j,hi.trans (canon_center A tag h e i),hj.trans (canon_center A tag h f j)⟩
  · intro e hs
    let g := move A true e
    have hr : (A (rep A true e)).IsStraight := by
      apply g.injective.image_injective
      rw [(move_spec A true e).1,show g '' segment ℝ (A (rep A true e)).start
        (A (rep A true e)).finish = segment ℝ (g (A (rep A true e)).start)
        (g (A (rep A true e)).finish) from
        image_segment ℝ g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap _ _,
        (move_ends A e).1,(move_ends A e).2]
      exact hs
    change g '' Schoenflies.poly (l (rep A true e))=_
    rw [frozen _ hr]; exact (move_spec _ _ _).1
  · intro e H hc ha hw'
    exact hb.2.2 e H hc ((canon_old A tag h e) ▸ ha) (Or.inr hw')

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.redraw_marked_actual_arcs
