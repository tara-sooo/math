import CurvedJ3.Routes

/-! # Geometric fields for downstream row/surface integration
At a strict intermediate visit the congruence crosses the same owner
between tags and the seam exchanges *different* true owners at exactly
the same point. At the final exterior end there is no owner exchange.
-/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set CurvedDudeney Function Straight
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

theorem congruence_owner (d : System D) (u : State d) : (congruence d u).1.2.1 = u.1.2.1 := by
  obtain ⟨⟨b,i,x⟩,h⟩ := u
  cases b <;> rfl
theorem F_tag (d : System D) (u : State d) : (F d u).1.1 = !u.1.1 := by
  obtain ⟨⟨b,i,x⟩,h⟩ := u
  cases b <;> rfl

theorem F_middle (d : System D) (u : State d) (ht : F d u ∉ exterior d ∪ singular d) :
    ordinary d (F d u).1.1 (F d u).1.2.2 ∧
    u.1.2.1 ≠ (F d u).1.2.1 ∧
    (F d u).1.2.2 ∈ frontier (piece D (F d u).1.1 u.1.2.1) ∧
    (F d u).1.2.2 ∈ frontier (piece D (F d u).1.1 (F d u).1.2.1) := by
  let z := congruence d u
  have hn : z ∉ exterior d ∪ singular d := ht
  let H := partition D z.1.1
  have hf := state_frontier d z
  have hz := H.subset_host z.1.2.1 ((H.closed _).closure_eq.le hf.1)
  have hI : z.1.2.2 ∈ interior (host X Y z.1.1) := by
    by_contra he
    exact hn (Or.inl ⟨subset_closure hz,he⟩)
  have ho : ordinary d z.1.1 z.1.2.2 := ⟨hI,fun h => hn (Or.inr h)⟩
  have hm := seam_spec d z
  rw [mateRel,if_pos ho] at hm
  have hi : z.1.2.1 = u.1.2.1 := congruence_owner d u
  exact ⟨ho,hi ▸ hm.1,hi ▸ hf,state_frontier d (F d u)⟩

theorem F_exterior (d : System D) (u : State d) (ht : F d u ∈ exterior d) :
    F d u = congruence d u ∧ (F d u).1.2.1 = u.1.2.1 := by
  have hh := (fixed_iff_terminal d (F d u)).mpr (Or.inl ht)
  have h : F d u = congruence d u := hh.symm.trans (seam_involutive d (congruence d u))
  exact ⟨h,h ▸ congruence_owner d u⟩

/-- Both ends of a crossing have the advertised physical tag, owner and point.
The closed endpoint motion law, valid even if the end itself is singular,
is `Route.motion_on_closure`. -/
theorem Route.one_step {d : System D} {U : Set ℝ} (R : Route d U)
    (j : Fin R.time) {r : ℝ} (hr : r ∈ U) :
    ∃ u : State d, ∃ v : State d, F d u = v ∧
      u.1.1 = (R.chart j.castSucc).1.1 ∧ u.1.2.1 = (R.chart j.castSucc).1.2.1 ∧ u.1.2.2 = R.point j.castSucc r ∧
      v.1.1 = (R.chart j.succ).1.1 ∧ v.1.2.1 = (R.chart j.succ).1.2.1 ∧ v.1.2.2 = R.point j.succ r ∧
      ((j.val+1 < R.time ∧ v ∉ exterior d ∪ singular d) ∨ (j.val+1=R.time ∧ v∈exterior d)) := by
  obtain ⟨u,hu,_,hb,hi,hx⟩ := R.lifting j.castSucc hr
  obtain ⟨v,hv,_,hb',hi',hx'⟩ := R.lifting j.succ hr
  have hf : F d u = v := by
    apply encode_injective d
    rw [← realF_encode,hu,hv]
    exact (iterate_succ_apply' (realF d) j.val r).symm
  have h := R.first r hr
  refine ⟨u,v,hf,hb,hi,hx,hb',hi',hx',?_⟩
  have hj := j.isLt
  by_cases ht : j.val+1 < R.time
  · left; refine ⟨ht,?_⟩
    rintro (he|hB)
    · exact h.2.2.2.2 (j.val+1) (by omega) ht (Or.inl (hv ▸ (encode_E d v).mpr he))
    · exact h.2.2.2.2 (j.val+1) (by omega) ht (Or.inr (hv ▸ (encode_B d v).mpr hB))
  · right
    have he : j.val+1=R.time := by omega
    refine ⟨he,(encode_E d v).mp ?_⟩
    have hvr : encode d v = (realF d)^[R.time] r := hv.trans (congrArg (fun n : ℕ => (realF d)^[n] r) he)
    rw [hvr,h.2.2.2.1]
    exact h.2.1

theorem Route.step_tags {d : System D} {U : Set ℝ} (R : Route d U) (hU : U.Nonempty)
    (j : Fin R.time) : (R.chart j.succ).1.1 = !(R.chart j.castSucc).1.1 ∧
    (j.val+1 < R.time → (R.chart j.castSucc).1.2.1 ≠ (R.chart j.succ).1.2.1) ∧
    (j.val+1 = R.time → (R.chart j.castSucc).1.2.1 = (R.chart j.succ).1.2.1) := by
  obtain ⟨r,hr⟩ := hU
  obtain ⟨u,v,rfl,hb,hi,_,hb',hi',_,ht⟩ := R.one_step j hr
  refine ⟨hb'.symm.trans ((F_tag d u).trans (congrArg Bool.not hb)),?_,?_⟩
  · intro hj
    have hv := (ht.resolve_right (fun h => hj.ne h.1)).2
    simpa only [← hi,← hi'] using (F_middle d u hv).2.1
  · intro hj
    have hv := (ht.resolve_left (fun h => h.1.ne hj)).2
    simpa only [← hi,← hi'] using (F_exterior d u hv).2.symm

#print axioms F_middle
#print axioms Route.step_tags
end RegularPolygonJordan.Dynamics
