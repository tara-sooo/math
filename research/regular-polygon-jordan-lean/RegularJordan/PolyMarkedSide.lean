import RegularJordan.PolyOneOwnerCollars
import RegularJordan.PolyCycleRaw
import RegularJordan.PolyArcDirections
import Schoenflies.BoundaryContinuity2

/-! Use one *actual* polygonal drawing per material, with every old slot
endpoint and every chosen straight midpoint retained as an actual (possibly
flat) vertex in one cyclic order. The predicates below concern the old
material's real arcs, not a postulated abstract rotation system. -/
noncomputable section
open Set Metric CurvedDudeney
open JordanDissection.PolygonalCoordinates PolygonDissection
open PolygonDissection.ProblemStatement
namespace CurvedJ3.PolyReplace
namespace MarkedSide
open scoped Classical

def extMap {C T : Set EPlane} (h : C ≃ₜ T) (x : EPlane) : EPlane :=
  if hx : x∈C then h ⟨x,hx⟩ else x

theorem extMap_on {C T : Set EPlane} (h : C ≃ₜ T) :
    ContinuousOn (extMap h) C ∧ InjOn (extMap h) C ∧ extMap h '' C=T := by
  constructor
  · apply continuousOn_iff_continuous_restrict.mpr
    have hc : Continuous (fun x : C => (h x).val) := continuous_subtype_val.comp h.continuous
    exact hc.congr (fun x => by simp [extMap,x.property])
  constructor
  · intro x hx y hy he
    have hh : (h ⟨x,hx⟩).val=(h ⟨y,hy⟩).val := by simpa only [extMap,dif_pos hx,dif_pos hy] using he
    exact congrArg Subtype.val (h.injective (Subtype.ext hh))
  · apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      simpa only [extMap,dif_pos hz] using (h ⟨z,hz⟩).property
    · intro z hz
      obtain ⟨x,hx⟩ := h.surjective (⟨z,hz⟩ : T)
      exact ⟨x.val,x.property,by simpa only [extMap,dif_pos x.property] using congrArg Subtype.val hx⟩

structure Drawing {E I : Type*} (P : Set EPlane) (A : E→Arc)
    (probe : I→E) (x : I→EPlane) (marks : Finset EPlane) where
  Q : Set EPlane
  jordan : IsJordanPiece Q
  m : ℕ
  raw : Schoenflies.PrePolygon m
  boundary : raw.carrier=frontier Q
  move : EPlane→EPlane
  continuous : ContinuousOn move (frontier P)
  monoMap : InjOn move (frontier P)
  whole : move '' frontier P=raw.carrier
  fixed : ∀ i z,z∈(A (probe i)).carrier → move z=z
  index : ∀ z∈marks,∃ j,raw.vertex j=move z
  compared : ∀ i,∃ r>0, ∀ z∈ball (x i) r,z∈interior P ↔ z∈interior Q
  bit : Bool
  side : ∀ (j : Fin (m+3)) (t : ℝ),0<t → t<1 →
    CellOrientation.SideAt (coords '' Q) (CycleRaw.preVertex raw j)
      (CycleRaw.preVertex raw (next j))
      (GeometricSubdivision.edgePoint (CycleRaw.preVertex raw j)
        (CycleRaw.preVertex raw (next j)) t) bit

theorem from_old {E I : Type*} [Finite E] [Finite I] (P : Set EPlane)
    (hp : IsJordanPiece P) (A : E→Arc) (cover : (⋃ e,(A e).carrier)=frontier P)
    (cross : ∀ e f,e≠f→∀ z∈(A e).carrier,z∈(A f).carrier→
      (z=(A e).start ∨ z=(A e).finish) ∧ (z=(A f).start ∨ z=(A f).finish))
    (probe : I→E) (x : I→EPlane) (stra : ∀ i,(A (probe i)).IsStraight)
    (cent : ∀ i,x i∈Beta.arcOpen (A (probe i))) (marks : Finset EPlane)
    (sub : (marks:Set EPlane)⊆frontier P) : Nonempty (Drawing P A probe x marks) := by
  classical
  obtain ⟨Q,hQ,poly,⟨h,hf⟩,localQ⟩ := single_owner_retains_collars P hp A cover cross probe x stra cent
  obtain ⟨hc,hi,hw⟩ := extMap_on h
  let M := marks.image (extMap h)
  have hM : ∀ j∈M.toList,j∈frontier Q := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hj)
    exact hw.le (mem_image_of_mem _ (sub hz))
  have qt := Alpha.jordanPieceTopology _ hQ
  obtain ⟨m,R,eq,hmark⟩ := Schoenflies.exists_prePolygon_points
    (Alpha.jordanCurve_iff_upstream.mp qt.2.2.2.2) poly M.toList hM
  obtain ⟨b,sb⟩ := CycleRaw.bit_of_pre R eq.symm qt.1.isClosed qt.2.2.2.1
  refine ⟨⟨Q,hQ,m,R,eq,extMap h,hc,hi,hw.trans eq.symm,?_,?_,fun i => (localQ i).2,b,sb⟩⟩
  · intro i z hz
    have hzC := cover.le (mem_iUnion.mpr ⟨probe i,hz⟩)
    simpa only [extMap,dif_pos hzC] using hf i z hz hzC
  · intro z hz
    exact hmark _ (Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hz))

namespace Drawing
variable {E I : Type*} {P : Set EPlane} {A : E→Arc} {probe : I→E} {x : I→EPlane}
  {marks : Finset EPlane} (w : Drawing P A probe x marks)

def Leaves (p : EPlane) (H : Set EPlane) : Prop :=
  ∃ j,w.raw.vertex j=w.move p ∧ w.raw.edge j⊆w.move '' H

theorem leaves_index {p : EPlane} {H : Set EPlane} {a : RawDirection.I w.m}
    (ha : w.raw.vertex a=w.move p) : w.Leaves p H ↔ w.raw.edge a⊆w.move '' H := by
  constructor
  · rintro ⟨k,hk,he⟩
    exact w.raw.vertex_inj (hk.trans ha.symm) ▸ he
  · exact fun h => ⟨a,ha,h⟩

theorem old_arc_ends {H : Set EPlane} {p q : EPlane}
    (arc : Schoenflies.IsArcBetween H p q) (sub : H⊆frontier P)
    (hp : p∈marks) (hq : q∈marks) : w.Leaves p H ↔ ¬w.Leaves q H := by
  obtain ⟨a,ha⟩ := w.index p hp
  obtain ⟨b,hb⟩ := w.index q hq
  rw [w.leaves_index ha,w.leaves_index hb]
  apply RawDirection.outgoing_xor
  · rw [ha,hb]; exact arc.image_of_injOn sub w.continuous w.monoMap
  · exact (image_mono sub).trans w.whole.le

theorem old_arc_nested {H K : Set EPlane} {p q r : EPlane}
    (ah : Schoenflies.IsArcBetween H p q) (ak : Schoenflies.IsArcBetween K p r)
    (sk : K⊆frontier P) (inc : H⊆K) (hp : p∈marks) (hq : q∈marks) (hr : r∈marks) :
    w.Leaves p H ↔ w.Leaves p K := by
  obtain ⟨a,ha⟩ := w.index p hp
  obtain ⟨b,hb⟩ := w.index q hq
  obtain ⟨c,hc⟩ := w.index r hr
  rw [w.leaves_index ha,w.leaves_index ha]
  apply RawDirection.nested_xor w.raw a b c
  · rw [ha,hb]; exact ah.image_of_injOn (inc.trans sk) w.continuous w.monoMap
  · rw [ha,hc]; exact ak.image_of_injOn sk w.continuous w.monoMap
  · exact image_mono inc
  · exact (image_mono sk).trans w.whole.le

theorem old_arc_join {H K : Set EPlane} {p q r : EPlane}
    (ah : Schoenflies.IsArcBetween H p q) (ak : Schoenflies.IsArcBetween K p r)
    (sh : H⊆frontier P) (sk : K⊆frontier P)
    (hp : p∈marks) (hq : q∈marks) (hr : r∈marks)
    (meet : H∩K ⊆ {p,q}) : w.Leaves p H ↔ ¬w.Leaves p K := by
  obtain ⟨a,ha⟩ := w.index p hp
  obtain ⟨b,hb⟩ := w.index q hq
  obtain ⟨c,hc⟩ := w.index r hr
  rw [w.leaves_index ha,w.leaves_index ha]
  apply RawDirection.neighboring_xor w.raw a b c
  · rw [ha,hb]; exact ah.image_of_injOn sh w.continuous w.monoMap
  · rw [ha,hc]; exact ak.image_of_injOn sk w.continuous w.monoMap
  · exact (image_mono sh).trans w.whole.le
  · exact (image_mono sk).trans w.whole.le
  · rintro z ⟨⟨u,hu,rfl⟩,v,hv,he⟩
    have : v=u := w.monoMap (sk hv) (sh hu) he
    subst v
    rw [ha,hb]
    rcases meet ⟨hu,hv⟩ with h|h
    · exact Or.inl (congrArg w.move h)
    · exact Or.inr (congrArg w.move h)
end Drawing
end MarkedSide
end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.MarkedSide.from_old
#print axioms CurvedJ3.PolyReplace.MarkedSide.Drawing.old_arc_ends
#print axioms CurvedJ3.PolyReplace.MarkedSide.Drawing.old_arc_join
