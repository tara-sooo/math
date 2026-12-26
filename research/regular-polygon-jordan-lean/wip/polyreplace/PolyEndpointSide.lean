import RegularJordan.PolyStraightSide
import CurvedJ3.PhysicalFlags

/-! Extend the old-side bit from within a retained middle to its actual
two ends. Each trim point is strictly inside an untrimmed physical
straight chart; the ends of an arbitrary Jordan subarc would *not*
permit this extension. -/
noncomputable section
namespace CurvedJ3.PolyReplace.StraightSide
open Set CurvedDudeney RegularPolygonJordan.Dynamics
open JordanDissection.PolygonalCoordinates PolygonDissection GeometricSubdivision
open PolygonDissection.ProblemStatement

theorem affine_at (F : ℝ→ᵃ[ℝ] EPlane) {L R : ℝ} (ne : L≠R) (a : ℝ) :
    edgePoint (coords (F L)) (coords (F R)) ((a-L)/(R-L))=coords (F a) := by
  rw [←coordinates,←F.apply_lineMap]
  congr 2
  simp only [AffineMap.lineMap_apply,smul_eq_mul,vsub_eq_sub,vadd_eq_add]
  field_simp [sub_ne_zero.mpr ne.symm]
  <;> ring

theorem extended_to_ends {P : Set EPlane} (hp : IsJordanPiece P)
    (F : ℝ→ᵃ[ℝ] EPlane) (inj : Function.Injective F) {L a b R : ℝ}
    (hLa : L<a) (hab : a<b) (hbR : b<R) (sub : F '' Icc L R⊆frontier P)
    {c : Bool} (hc : Along (coords '' P) (coords (F a)) (coords (F b)) c) :
    ∀ y∈Icc a b,CellOrientation.SideAt (coords '' P) (coords (F a)) (coords (F b)) (coords (F y)) c := by
  have lr := (hLa.trans hab).trans hbR
  have ps : segment ℝ (F L) (F R)⊆frontier P := by
    rw [←image_segment,segment_eq_Icc lr.le]; exact sub
  obtain ⟨d,hd⟩ := exists_along hp (inj.ne lr.ne) ps
  let s (z : ℝ) := (z-L)/(R-L)
  have hpos : 0<R-L := sub_pos.mpr lr
  have sht (z : ℝ) (hz : L<z) (hz' : z<R) : 0<s z ∧ s z<1 :=
    ⟨div_pos (sub_pos.mpr hz) hpos,(div_lt_one hpos).mpr (sub_lt_sub_right hz' _)⟩
  have ab : s a<s b := (div_lt_div_iff_of_pos_right hpos).mpr (sub_lt_sub_right hab L)
  have es (z : ℝ) : edgePoint (coords (F L)) (coords (F R)) (s z)=coords (F z) :=
    affine_at F lr.ne z
  have lift (y : ℝ) (lo : L<y) (hi : y<R) :
      CellOrientation.SideAt (coords '' P) (coords (F a)) (coords (F b)) (coords (F y)) d := by
    obtain ⟨hy,hy'⟩ := sht y lo hi
    have g := hd (s y) hy hy'
    rw [es] at g
    simpa only [es] using CellOrientation.sideAt_subsegment _ _ _ _ (s a) (s b) ab d g
  let y := (a+b)/2
  have eqy : edgePoint (coords (F a)) (coords (F b)) (1/2)=coords (F y) := by
    rw [←coordinates,←F.apply_lineMap]
    congr 2
    simp only [AffineMap.lineMap_apply,smul_eq_mul,vsub_eq_sub,vadd_eq_add,y]; ring
  have old := hc (1/2) (by norm_num) (by norm_num)
  have new := lift y (by dsimp [y]; linarith) (by dsimp [y]; linarith)
  rw [←eqy] at new
  have eq := CellOrientation.sideAt_unique _ _ _ (1/2) (coords.injective.ne (inj.ne hab.ne)) _ _ old new
  intro z hz
  rw [eq]; exact lift z (hLa.trans_le hz.1) (hz.2.trans_lt hbR)

variable {X Y : Set EPlane} {D : Dissection X Y 3} {d : System D}

theorem visit_affine (v : Visit d) : ∃ F : ℝ→ᵃ[ℝ] EPlane,v.coord=⇑F := by
  let g := (pull D v.tag v.owner).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  let f := (v.1.route.iso v.2.castSucc).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  let shift := (AffineEquiv.constVAdd ℝ ℝ (-(packing d).off v.chart)).toAffineMap
  refine ⟨g.comp (v.chart.axis.comp (shift.comp f)),?_⟩
  funext t
  change g (v.chart.axis (f t-(packing d).off v.chart))=
    g (v.chart.axis (-(packing d).off v.chart+f t))
  rw [sub_eq_add_neg,add_comm (f t)]

theorem actual_trim_ends (v : Visit d) {c : Bool}
    (hc : Along (coords '' D.pieces v.owner) (coords v.left) (coords v.right) c)
    (k : Bool) : CellOrientation.SideAt (coords '' D.pieces v.owner) (coords v.left) (coords v.right)
      (coords (v.coord (Flags.time v.1 k))) c := by
  obtain ⟨_,lo,hi,_,eq,_⟩ := record_ends d v.1.1
  obtain ⟨F,hF⟩ := visit_affine v
  have finj : Function.Injective F := hF ▸ v.unit_speed.injective
  have ts := v.1.trim
  have left := eq.le (ts.2 (left_mem_Icc.mpr ts.1.le))
  have right := eq.le (ts.2 (right_mem_Icc.mpr ts.1.le))
  let L := (lo+v.1.lo)/2
  let R := (hi+v.1.hi)/2
  have before : L<v.1.lo := by dsimp [L]; linarith only [left.1]
  have after : v.1.hi<R := by dsimp [R]; linarith only [right.2]
  have sub : F '' Icc L R⊆frontier (D.pieces v.owner) := by
    rintro _ ⟨w,hw,rfl⟩
    apply (show v.coord w∈frontier (D.pieces v.owner) → F w∈frontier (D.pieces v.owner) from
      fun t => by simpa only [hF] using t)
    apply v.on_owner (eq.ge ?_)
    exact ⟨(show lo<L by dsimp [L]; linarith only [left.1]).trans_le hw.1,
      hw.2.trans_lt (show R<hi by dsimp [R]; linarith only [right.2])⟩
  have along : Along (coords '' D.pieces v.owner) (coords (F v.1.lo)) (coords (F v.1.hi)) c := by
    simpa only [Visit.left,Visit.right,hF] using hc
  have tmem : Flags.time v.1 k∈Icc v.1.lo v.1.hi := by
    cases k
    · exact left_mem_Icc.mpr ts.1.le
    · exact right_mem_Icc.mpr ts.1.le
  simpa only [Visit.left,Visit.right,hF] using
    extended_to_ends (D.jordan _) F finj before ts.1 after sub along _ tmem

end CurvedJ3.PolyReplace.StraightSide
#print axioms CurvedJ3.PolyReplace.StraightSide.actual_trim_ends
