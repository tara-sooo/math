import RegularJordan.ActualCapFull
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-! # Actual sorted subdivision of each original side and its lengths

The numbers are not guessed by a cap checker: an interval of a physical
band has one length common to both of its cap ends, and the intervals
of an original (possibly rotated or reflected) side telescope to its length.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

def bandLength (B : Band d) : ℝ := high B - low B
theorem bandLength_pos (B : Band d) : 0 < bandLength B := sub_pos.mpr (limits_spec B).1

theorem true_length (v : Port d b) : dist (head v) (foot v) = bandLength v.1.1 := by
  change dist (v.1.1.route.point _ (low v.1.1)) (v.1.1.route.point _ (high v.1.1)) = _
  rw [(v.1.1.route.point_isometry _).dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (limits_spec _).1.le)]
  unfold bandLength
  ring

theorem end_distance (v : Port d b) {p q : Plane} (ne : p≠q)
    (rP : p∈refined d b) (rQ : q∈refined d b) (seg : fullClosed v=segment ℝ p q) :
    bandLength v.1.1 = dist p q := by
  have endpoint (x : Plane) (hx : x∈refined d b) (hy : x∈fullClosed v) :
      x=head v ∨ x=foot v := by
    by_contra e
    exact hx.2 (mem_iUnion.mpr ⟨v,(full_trim v).ge ⟨hy,e⟩⟩)
  have hp := endpoint p rP (seg.ge (left_mem_segment ℝ p q))
  have hq := endpoint q rQ (seg.ge (right_mem_segment ℝ p q))
  rw [← true_length v]
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · exact (ne (hp.trans hq.symm)).elim
  · rw [hp,hq]
  · rw [hp,hq,dist_comm]
  · exact (ne (hp.trans hq.symm)).elim

structure SideChain (d : System D) (b : Bool) (p q : Plane) where
  n : ℕ
  positive : 0<n
  t : Fin (n+1) ↪o ℝ
  zero : t 0=0
  one : t (Fin.last n)=1
  cuts : ∀ x, x ∈ range t ↔ x∈Icc 0 1 ∧ AffineMap.lineMap p q x ∈ refined d b
  port : Fin n → Port d b
  intervals : ∀ j, fullClosed (port j) = segment ℝ (AffineMap.lineMap p q (t j.castSucc)) (AffineMap.lineMap p q (t j.succ))
  insides : ∀ j s, s∈Ioo (t j.castSucc) (t j.succ) → AffineMap.lineMap p q s∈fullOpen (port j)

theorem chain_exists (full : (⋃ z : Port d b, fullClosed z)=rim d b)
    {p q : Plane} (ne : p≠q) (side : segment ℝ p q ⊆ rim d b)
    (hp : p∈refined d b) (hq : q∈refined d b) : Nonempty (SideChain d b p q) := by
  let f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p q
  have fi : Injective f := AffineMap.lineMap_injective ℝ ne
  let Z := (Icc 0 1 : Set ℝ) ∩ (f ⁻¹' refined d b)
  have fin : Z.Finite := ((refined_finite full).preimage fi.injOn).subset inter_subset_right
  let Q := fin.toFinset
  have spec (x : ℝ) : x∈Q ↔ x∈Icc 0 1 ∧ f x∈refined d b := fin.mem_toFinset
  have zero : 0∈Q := (spec _).mpr ⟨⟨le_rfl,zero_le_one⟩,by simpa [f] using hp⟩
  have one : 1∈Q := (spec _).mpr ⟨⟨zero_le_one,le_rfl⟩,by simpa [f] using hq⟩
  have two : 1<Q.card := Finset.one_lt_card.mpr ⟨0,zero,1,one,zero_ne_one⟩
  let n := Q.card-1
  have nq : Q.card=n+1 := by dsimp [n]; omega
  let t := Q.orderEmbOfFin nq
  have rangeT : Set.range t = Q := Finset.range_orderEmbOfFin Q nq
  have cuts (s : ℝ) : s ∈ range t ↔ s∈Icc 0 1 ∧ f s∈refined d b := by rw [rangeT]; exact spec _
  have every (i : Fin (n+1)) := (cuts _).mp ⟨i,rfl⟩
  obtain ⟨i,hi⟩ := rangeT.ge zero
  obtain ⟨k,hk⟩ := rangeT.ge one
  have zt : t 0=0 := le_antisymm ((t.monotone (Fin.zero_le i)).trans_eq hi) (every 0).1.1
  have ot : t (Fin.last n)=1 := le_antisymm (every _).1.2 (hk ▸ t.monotone (Fin.le_last k))
  have fd (j : Fin n) : t j.castSucc < t j.succ := t.strictMono (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
  have clean (j : Fin n) (s : ℝ) (h : s∈Ioo (t j.castSucc) (t j.succ)) : f s∉refined d b := by
    intro hs
    have rr : s∈range t := (cuts s).mpr ⟨⟨(every _).1.1.trans h.1.le,h.2.le.trans (every _).1.2⟩,hs⟩
    obtain ⟨a,rfl⟩ := rr
    have l : j.castSucc<a := t.lt_iff_lt.mp h.1
    have r : a<j.succ := t.lt_iff_lt.mp h.2
    change j.val<a.val at l
    change a.val<j.val+1 at r
    omega
  have get (j : Fin n) := side_cell ne side (every j.castSucc).1.1 (every j.succ).1.2
    (fd j) (every j.castSucc).2 (every j.succ).2 (clean j)
  exact ⟨⟨n,by dsimp [n]; omega,t,zt,ot,cuts,fun j => (get j).choose,
    fun j => (get j).choose_spec.1.1,fun j => (get j).choose_spec.1.2⟩⟩

theorem side_dist {p q : Plane} (c : SideChain d b p q) (ne : p ≠ q) (j : Fin c.n) :
    bandLength (c.port j).1.1 = (c.t j.succ - c.t j.castSucc) * dist p q := by
  have h (i : Fin (c.n+1)) := ((c.cuts _).mp ⟨i,rfl⟩).2
  have lt : c.t j.castSucc < c.t j.succ := c.t.strictMono (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
  have ne' := (AffineMap.lineMap_injective ℝ ne).ne lt.ne
  rw [end_distance (c.port j) ne' (h _) (h _) (c.intervals j),dist_lineMap_lineMap,
    Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr lt.le)]
  ring

theorem side_total {p q : Plane} (c : SideChain d b p q) (ne : p≠q) :
    ∑ j : Fin c.n, bandLength (c.port j).1.1 = dist p q := by
  simp_rw [side_dist c ne]
  rw [← Finset.sum_mul,Finset.sum_sub_distrib]
  have a := Fin.sum_univ_succ (fun j => c.t j)
  have h := Fin.sum_univ_castSucc (fun j => c.t j)
  have one : (∑ j : Fin c.n,c.t j.succ) - (∑ j : Fin c.n,c.t j.castSucc)=1 := by
    rw [c.zero] at a
    rw [c.one] at h
    linarith
  rw [one,one_mul]

theorem chain_unique_ports {p q : Plane} (c : SideChain d b p q) (ne : p≠q) : Injective c.port := by
  intro i j h
  let f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p q
  have fi : Injective f := AffineMap.lineMap_injective ℝ ne
  have order (r : Fin c.n) := (c.t.strictMono (show r.castSucc < r.succ from Fin.castSucc_lt_succ)).le
  have im (k : Fin c.n) : f '' Icc (c.t k.castSucc) (c.t k.succ) = fullClosed (c.port k) := by
    rw [← segment_eq_Icc (order k),image_segment,c.intervals]
  have eq : Icc (c.t i.castSucc) (c.t i.succ) = Icc (c.t j.castSucc) (c.t j.succ) :=
    fi.image_injective ((im i).trans ((congrArg fullClosed h).trans (im j).symm))
  have ij := c.t.injective ((Set.Icc_eq_Icc_iff (order i)).mp eq).1
  exact Fin.castSucc_injective _ ij

#print axioms chain_exists
#print axioms chain_unique_ports
#print axioms side_total
end RegularJordan.ActualSlots.Cap
