import CurvedJ3.PhysicalBandFibers
import RegularJordan.ActualResidual

/-! # The two incident owners retain exactly the same seam points -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots
open CurvedDudeney RegularPolygonJordan.Dynamics Set MiddleSlots
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

def insideTrim (u : State d) : Prop :=
  ∃ b : Band d, ∃ t ∈ Ioo b.lo b.hi, b.crosses t u

theorem inside_iff (u : State d) {i : Fin 3} {x : Plane} (h : intrinsic d u = (i,x)) :
    insideTrim u ↔ x ∈ ⋃ j : Index d i, mid d i j \ {l d i j,r d i j} := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨b,t,ht,j,hj⟩
    let v : Visit d := ⟨b,j⟩
    have he : (i,x) = (v.owner,v.coord t) := h.symm.trans hj
    obtain ⟨hi,hx⟩ := Prod.mk.inj he
    refine ⟨⟨v,hi.symm⟩,⟨t,⟨ht.1.le,ht.2.le⟩,hx.symm⟩,?_⟩
    change x ∉ ({v.coord b.lo,v.coord b.hi} : Set Plane)
    rw [hx,mem_insert_iff,mem_singleton_iff]
    exact fun e => e.elim (fun z => ht.1.ne' (v.unit_speed.injective z))
      (fun z => ht.2.ne (v.unit_speed.injective z))
  · rintro ⟨k,⟨t,ht,et⟩,hn⟩
    let v := k.1
    change v.coord t = x at et
    change x ∉ ({v.coord v.1.lo,v.coord v.1.hi} : Set Plane) at hn
    rw [← et,mem_insert_iff,mem_singleton_iff] at hn
    refine ⟨v.1,t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,v.2,?_⟩
    · exact fun he => hn (Or.inl (congrArg v.coord he.symm))
    · exact fun he => hn (Or.inr (congrArg v.coord he))
    · exact h.trans (Prod.ext k.2.symm et.symm)

def survives (u : State d) : Prop := (intrinsic d u).2 ∈ remaining d (intrinsic d u).1

theorem survives_iff (u : State d) : survives u ↔ ¬ insideTrim u := by
  rw [inside_iff u (i := (intrinsic d u).1) (x := (intrinsic d u).2) rfl]
  exact ⟨fun h => h.2,fun h => ⟨intrinsic_frontier u,h⟩⟩

theorem survives_seam (u : State d) : survives (seam d u) ↔ survives u := by
  have step (v : State d) (h : insideTrim v) : insideTrim (seam d v) := by
    obtain ⟨b,t,ht,hb⟩ := h
    exact ⟨b,t,ht,(b.at_seam (b.trim.2 ⟨ht.1.le,ht.2.le⟩) _ hb).1⟩
  rw [survives_iff,survives_iff]
  apply not_congr
  refine ⟨fun h => ?_,step u⟩
  have h' := step _ h
  rwa [seam_involutive] at h'

theorem survives_motion (u : State d) : survives (congruence d u) ↔ survives u := by
  unfold survives
  rw [intrinsic_congruence]

/-- The actual singular path never has to jump a deleted interval.
Otherwise reversing these equivalences would put its singular endpoint
inside a regular band. -/
theorem singular_path_survives {u : State d} {n : ℕ} (hit : (F d)^[n] u ∈ singular d) :
    ∀ j ≤ n, survives ((F d)^[j] u) := by
  have last : survives ((F d)^[n] u) := by
    rw [survives_iff]
    rintro ⟨b,t,ht,hb⟩
    exact (b.at_seam (b.trim.2 ⟨ht.1.le,ht.2.le⟩) _ hb).2 hit
  have iter (k : ℕ) : survives ((F d)^[k] u) ↔ survives u := by
    induction k with
    | zero => exact Iff.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (survives_seam _).trans ((survives_motion _).trans ih)
  exact fun j _ => (iter j).mpr ((iter n).mp last)

#print axioms survives_seam
#print axioms singular_path_survives
end RegularJordan.ActualSlots
