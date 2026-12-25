import RegularJordan.PolyGraphGlue
import CurvedDudeney.Alpha.Extraction
import CurvedDudeney.Gamma

/-!
# The real replacement of each original Jordan owner cycle is again Jordan

No new Jordan traversals are supplied: injectively parametrized actual
old arcs, matching new arcs, and the two nonintersection tests suffice.
Both the original and new edges are allowed independent parametrizations.
-/
noncomputable section
open Set Function CurvedDudeney CurvedDudeney.Alpha CurvedDudeney.Gamma
namespace CurvedJ3.PolyReplace

theorem arc_graph_tips {E : Type*} (A : E→Arc)
    (hc : ∀ e f, e≠f → ∀ x∈(A e).carrier, x∈(A f).carrier →
      (x=(A e).start ∨ x=(A e).finish) ∧ (x=(A f).start ∨ x=(A f).finish)) :
    ∀ e f, e≠f → ∀ s t, (A e).point s=(A f).point t →
      (s=⊥ ∨ s=⊤) ∧ (t=⊥ ∨ t=⊤) := by
  intro e f hne s t he
  have h := hc e f hne ((A e).point s) (mem_range_self _) (he ▸ mem_range_self t)
  constructor
  · exact h.1.imp (fun h => (A e).injective h) (fun h => (A e).injective h)
  · exact h.2.imp (fun h => (A f).injective (he.symm.trans h))
      (fun h => (A f).injective (he.symm.trans h))

theorem union_arc_ranges {E : Type*} (A : E→Arc) :
    (⋃ e, (A e).carrier)=range (uncurry (fun e => (A e).point)) := by
  ext x; simp only [mem_iUnion,Arc.carrier,mem_range,Prod.exists,uncurry]

/-- An owner's union of new edges is a genuine simple closed curve, by
transporting its *original* traversal through the actual edgewise graph
homeomorphism. `E` may be the subtype of one owner's physical edges. -/
theorem redraw_actual_jordan_cycle {E : Type*} [Finite E] (A : E→Arc) (B : E→Set Plane)
    (ha : IsJordanCurve (⋃ e, (A e).carrier))
    (hb : ∀ e, Schoenflies.IsArcBetween (B e) (A e).start (A e).finish)
    (hac : ∀ e f, e≠f → ∀ x∈(A e).carrier, x∈(A f).carrier →
      (x=(A e).start ∨ x=(A e).finish) ∧ (x=(A f).start ∨ x=(A f).finish))
    (hbc : ∀ e f, e≠f → ∀ x∈B e, x∈B f →
      (x=(A e).start ∨ x=(A e).finish) ∧ (x=(A f).start ∨ x=(A f).finish)) :
    IsJordanCurve (⋃ e, B e) := by
  choose b hbe hb0 hb1 using fun e => arc_of_upstream (hb e)
  have hbb : ∀ e f, e≠f → ∀ x∈(b e).carrier, x∈(b f).carrier →
      (x=(b e).start ∨ x=(b e).finish) ∧ (x=(b f).start ∨ x=(b f).finish) := by
    simpa only [hbe,hb0,hb1] using hbc
  obtain ⟨h,_⟩ := finite_redrawing_homeo (fun e => (A e).point) (fun e => (b e).point)
    (⊥ : ArcParam) ⊤ (fun e => (A e).continuous) (fun e => (b e).continuous)
    (fun e => (A e).injective) (fun e => (b e).injective)
    (fun e => (hb0 e).symm) (fun e => (hb1 e).symm)
    (arc_graph_tips A hac) (arc_graph_tips b hbb)
  have ha' : IsJordanCurve (range (uncurry (fun e => (A e).point))) :=
    union_arc_ranges A ▸ ha
  obtain ⟨γ,hc,hi,hr⟩ := ha'
  have hh := reparametrize_carrier h γ hc hi hr
  have hu : (⋃ e,B e)=range (uncurry (fun e => (b e).point)) := by
    simpa only [hbe] using union_arc_ranges b
  rw [hu]
  exact hh

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.redraw_actual_jordan_cycle
