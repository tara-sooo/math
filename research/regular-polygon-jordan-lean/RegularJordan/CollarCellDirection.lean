import RegularJordan.ActualCapFull
import RegularJordan.ActualRegularChords
import RegularJordan.CollarMotion

/-! Positive time on one exterior band and positive traversal of an
original row need not agree. With both directions explicit, a trim
mark is an entry precisely when its *true* endpoint is the upper end
of the ordered original side cell. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.CollarCellDirection
open Set CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open ActualSlots Cap JordanDissection.PolygonalCoordinates
open scoped Classical Real
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

attribute [local instance] Complex.finrank_real_complex_fact

def unit (x : Plane) := ‖x‖⁻¹ • x
theorem unit_scale (v : Plane) {k : ℝ} (hk : 0<k) : unit (k • v)=unit v := by
  rw [unit,unit,norm_smul,Real.norm_of_nonneg hk.le,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hk.ne',mul_one]
theorem unit_reverse (p q : Plane) : unit (p-q)= -unit (q-p) := by
  rw [←neg_sub q p]
  rw [unit, unit, norm_neg, smul_neg]
theorem unit_ne {p q : Plane} (h : p≠q) : unit (q-p)≠0 :=
  smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm))) (sub_ne_zero.mpr h.symm)
theorem ne_neg (p : Plane) (hp : p≠0) : p≠ -p := by
  intro he
  apply hp
  ext i
  have e := congrArg (fun x : Plane=> x i) he
  change p i= - (p i) at e
  change p i=0
  linarith

def portAffine (v : CapPort.End d) : ℝ →ᵃ[ℝ] Plane :=
  let R := v.1.route
  let j := CapPort.stage v
  let shift := (AffineEquiv.constVAdd ℝ ℝ (-(packing d).off (R.chart j))).toAffineMap
  let f := (R.iso j).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  (R.chart j).axis.comp (shift.comp f)

theorem portAffine_apply (v : CapPort.End d) (t : ℝ) : portAffine v t=CapPort.point v t := by
  let R := v.1.route
  let j := CapPort.stage v
  change (R.chart j).axis (-(packing d).off (R.chart j)+R.iso j t)=
    (R.chart j).axis (R.iso j t-(packing d).off (R.chart j))
  rw [sub_eq_add_neg,add_comm]

theorem affine_diff (F : ℝ→ᵃ[ℝ] Plane) {a b x y : ℝ} (h : a<b) :
    F y-F x=((y-x)/(b-a)) • (F b-F a) := by
  change F y-ᵥ F x=((y-x)/(b-a)) • (F b-ᵥ F a)
  rw [← F.linearMap_vsub,← F.linearMap_vsub,← F.linear.map_smul]
  congr 1
  change y-x=(y-x)/(b-a)*(b-a)
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')).symm

theorem trim_direction (v : CapPort.End d) :
    unit (CapPort.point v v.1.hi-CapPort.point v v.1.lo)=
      unit (CapPort.point v (high v.1)-CapPort.point v (low v.1)) := by
  simp_rw [←portAffine_apply]
  rw [affine_diff (portAffine v) (limits_spec v.1).1,unit_scale _ (div_pos (sub_pos.mpr v.1.trim.1)
    (sub_pos.mpr (limits_spec v.1).1))]

theorem sign_at_upper {a c lo hi p q:Plane} (ac : a≠c) (pq : p≠q) {rise e : Bool}
    (order : (lo=a ∧ hi=c) ∨ (lo=c ∧ hi=a))
    (positive : ∃ k:ℝ,0<k ∧ c-a=k • (q-p))
    (side : (if rise then unit (hi-lo) else -unit (hi-lo))=unit (q-p)) :
    (e=rise ↔ (if e then hi else lo)=c) := by
  obtain ⟨k,hk,rel⟩ := positive
  have axis : unit (c-a)=unit (q-p) := by rw [rel,unit_scale _ hk]
  have neg : -(unit (q-p))≠unit (q-p) := (ne_neg _ (unit_ne pq)).symm
  rcases order with ⟨hlo,hhi⟩|⟨hlo,hhi⟩ <;> subst lo <;> subst hi
  · have hr : rise=true := by cases rise <;> simp_all
    subst rise
    cases e <;> simp [ac]
  · have axis' : unit (a-c)= -unit (q-p) := (unit_reverse a c).trans (congrArg Neg.neg axis)
    have hr : rise=false := by cases rise <;> simp_all
    subst rise
    cases e <;> simp [ac]

theorem complex_unit (p q : Plane) :
    CollarMotion.Z (unit (q-p))=‖q-p‖⁻¹ • (CollarMotion.Z q-CollarMotion.Z p) := by
  rw [unit,map_smul,map_sub]

local notation "nxt" => PolygonDissection.ProblemStatement.next
def edgeDir (c u : ℂ) (n : ℕ) (i : Fin n) := CollarMotion.Z
  (unit (vertex c u n (nxt i)-vertex c u n i))

theorem positive_turn (c : ℂ) {u : ℂ} {n : ℕ} (hu : u≠0) (hn : 3≤n) (i : Fin n) :
    Complex.orientation.oangle (edgeDir c u n i) (edgeDir c u n (nxt i))=
      ((2/(n:ℝ)*π:ℝ):Real.Angle) := by
  let m (j : Fin n) := ‖vertex c u n (nxt j)-vertex c u n j‖⁻¹
  have positive (j : Fin n) : 0 < m j := inv_pos.mpr (norm_pos_iff.mpr
    (sub_ne_zero.mpr ((vertex_injective c hu n).ne (PolygonDissection.SimplePolygonLocal.next_ne_self hn j))))
  have dirs (j : Fin n) : edgeDir c u n j=m j • Rim.chord c u n j.val := by
    rw [edgeDir,complex_unit]
    change _ • (CollarMotion.Z (coord (Rim.point c u n (nxt j).val))-
      CollarMotion.Z (coord (Rim.point c u n j.val)))=_
    simp only [coord_eq_repr,LinearIsometryEquiv.symm_apply_apply,ActualRegularChords.nextPoint]
    rfl
  rw [dirs,dirs,Complex.orientation.oangle_smul_left_of_pos _ _ (positive i),
    Complex.orientation.oangle_smul_right_of_pos _ _ (positive (nxt i))]
  exact ActualRegularChords.true_turn c hu hn i

#print axioms trim_direction
#print axioms sign_at_upper
#print axioms positive_turn
end RegularJordan.CollarCellDirection
