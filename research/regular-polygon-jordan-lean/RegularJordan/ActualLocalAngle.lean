import RegularJordan.CollarRimRead
import RegularJordan.CollarAngleInput
import RegularJordan.ActualRows

/-! Weak angular conservation on every physically named component, from
the old three Jordan disks. No arbitrary cyclic sign assignment, tangent
outside the finitely many actual straight collars, or angle ledger is an
input. Reflections use the original individual Euclidean motions. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Collar
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open PhysicalRead HLevel
open scoped Classical Real
attribute [local instance] Complex.finrank_real_complex_fact
local notation "nxt" => PolygonDissection.ProblemStatement.next
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool)

theorem selected_at (m : Rect.Ends p→Bool)
    (flip : ∀ k,m ((chart p b).symm (k,false))≠m ((chart p b).symm (k,true)))
    (g : Groups p b) (e v : Bool) (h : m ((chart p b).symm (g,e))=v) :
    occ p b m flip v g=(chart p b).symm (g,e) := by
  let a : {z : Groups p b×Bool // m ((chart p b).symm z)=v} := ⟨(g,e),h⟩
  let pick:=pickSide (fun z => m ((chart p b).symm z)) flip v
  exact congrArg (fun k=> (chart p b).symm k.val) (pick.symm_apply_apply a)

theorem mark_pair {f : Bool→Bool} {e : Bool} (h : f e=true) (k:f (!e)=false) : f false≠f true := by
  cases e
  · exact fun eq=>(by decide : true ≠ false) (h.symm.trans (eq.trans k))
  · exact fun eq=>Bool.false_ne_true (k.symm.trans (eq.trans h))

def actual_read (C : Cap.Complete d) (M : Bool→Finset Plane) (c : ℂ) {u : ℂ} {n : ℕ}
    (hu : u≠0) (hn : 3≤n) (host : Dynamics.host X Y b=RegularJordan.host c u n)
    (mark : M b=Finset.univ.image (vertex c u n))
    (ch : ∀ i:Fin n,Cap.SideChain d b (vertex c u n i) (vertex c u n (nxt i))) :
    LocalRead Complex.orientation p M C b n := by
  let A:=enter (senseAt b) p
  have rim := actual_gap p b C c hu hn host ch M mark
  have both (k : Groups p b) : A ((chart p b).symm (k,false))≠A ((chart p b).symm (k,true)) := by
    cases k with
    | inl i => exact (inner_flags p b i).1
    | inr g =>
      obtain ⟨e,a,h,_⟩ := rim g
      exact mark_pair (f:=fun i => enter (senseAt b) p (rimFlag p b g i)) (e:=e) a h
  refine ⟨senseAt b,vector p b,vector_ne p b,real_pair p b,both,?_,?_⟩
  · intro i
    let L:=fun e:Bool=>(chart p b).symm (Sum.inl i,e)
    have diff := both (Sum.inl i)
    have opp := (inner_flags p b i).2
    by_cases h : A (L false)=false
    · have k : A (L true)=true := by
        by_contra hh
        exact diff (h.trans (Bool.eq_false_iff.mpr hh).symm)
      rw [selected_at p b A both (.inl i) false false h,selected_at p b A both (.inl i) true true k]
      exact opp
    · have k : A (L false)=true := Bool.eq_true_of_not_eq_false h
      have f : A (L true)=false := Bool.eq_false_iff.mpr (fun y=>diff (k.trans y.symm))
      rw [selected_at p b A both (.inl i) true false f,selected_at p b A both (.inl i) false true k]
      simpa only [neg_neg] using (congrArg Neg.neg opp).symm
  · intro g
    obtain ⟨e,h,k,turn⟩ := rim g
    rw [selected_at p b A both (.inr g) e true h,selected_at p b A both (.inr g) (!e) false k]
    exact turn

variable {c u y v : ℂ} {m n : ℕ} {D' : Dissection (RegularJordan.host c u m) (RegularJordan.host y v n) 3}
variable {d' : System D'}

theorem weak_angle (R : Cap.RegularCaps c u y v m n d') (hu : u≠0) (hv : v≠0) (hm : 3 ≤ m) (hn : 3≤n)
    (p : Pieces d') : CurvedJ3.CellLedger.WeakAngle m n (Accounting.row (Cap.regularMarks c u y v m n) p) := by
  let M:=Cap.regularMarks c u y v m n
  let S:=actual_read p false R.cover M c hu hm rfl rfl R.source
  let T:=actual_read p true R.cover M y hv hn rfl rfl R.target
  apply actual_fraction Complex.orientation p M R.cover (by omega : 0 < m) (by omega : 0 < n) S T 1 one_ne_zero
    (fun _=>∅)
  intro a
  have eq : (senseAt (d:=d') true)=movedAlong (senseAt false) := funext sense_motion
  have sPair : ∀ r,enter (senseAt false) p (r,false)≠enter (senseAt false) p (r,true) := real_pair p false
  have tPair : ∀ r,enter (movedAlong (senseAt false)) p (r,false)≠enter (movedAlong (senseAt false)) p (r,true) :=
    by rw [← eq]; exact real_pair p true
  refine ⟨CollarMotion.linear (D'.motion a.val.val.1),?_⟩
  change (_ ∧ onRect p (enter (senseAt true) p) (vector p true) (real_pair p true) true a=_ ∧
    onRect p (enter (senseAt true) p) (vector p true) (real_pair p true) false a=_) ∨
    (_ ∧ onRect p (enter (senseAt true) p) (vector p true) (real_pair p true) true a=_ ∧
    onRect p (enter (senseAt true) p) (vector p true) (real_pair p true) false a=_)
  simp_rw [eq]
  exact physical_read_transport p (senseAt false) (vector p false) (vector p true) sPair tPair (vector_motion p) a

#print axioms actual_read
#print axioms weak_angle
end RegularJordan.ActualSlots.Collar
