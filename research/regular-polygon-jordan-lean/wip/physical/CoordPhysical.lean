import CurvedJ3.CarrierCoordinates
import CurvedJ3.PhysicalDynamics

/-! # Encoding exactly the actual selected, tagged physical states
Every coordinate belongs to exactly one genuine open Euclidean segment.
All finite sets of carriers and their injectivity are constructed here. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set CurvedDudeney Straight Function Coordinates
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

def Chart (d : System D) := {w : Bool × Fin 3 × Set Plane //
  MaximalIn (frontier (piece D w.1 w.2.1)) w.2.2 ∧ Metric.diam w.2.2 ∈ d.lengths}

instance chartFinite (d : System D) : Finite (Chart d) := by
  let S (b : Bool) (i : Fin 3) := {A : Set Plane | MaximalIn (frontier (piece D b i)) A ∧
    Metric.diam A ∈ d.lengths}
  letI (b : Bool) (i : Fin 3) : Finite ↥(S b i) := (d.sel b).1 i
  let f : Chart d → Σ b : Bool, Σ i : Fin 3, ↥(S b i) :=
    fun g => ⟨g.1.1,g.1.2.1,⟨g.1.2.2,g.2⟩⟩
  exact Finite.of_injective f fun _ _ h => Subtype.ext (congrArg
    (fun v : Σ b : Bool, Σ i : Fin 3, ↥(S b i) => (v.1,v.2.1,v.2.2.1)) h)

noncomputable instance chartFintype (d : System D) : Fintype (Chart d) := Fintype.ofFinite _

def chartOf (d : System D) (u : State d) : Chart d :=
  ⟨(u.1.1,u.1.2.1,carrier d u),(carrier_spec d u).1,(carrier_spec d u).2.1⟩

def Chart.p {d : System D} (c : Chart d) : Plane := c.2.1.1.choose
def Chart.q {d : System D} (c : Chart d) : Plane := c.2.1.1.choose_spec.choose
theorem Chart.ends {d : System D} (c : Chart d) :
    c.p ≠ c.q ∧ c.1.2.2 = segment ℝ c.p c.q := c.2.1.1.choose_spec.choose_spec

def packing (d : System D) : Packing (Chart d) where
  len := fun c => dist c.p c.q
  pos := fun c => dist_pos.mpr c.ends.1

def Chart.axis {d : System D} (c : Chart d) := Coordinates.line c.p c.q
theorem Chart.unitSpeed {d : System D} (c : Chart d) : Isometry c.axis := line_isometry c.ends.1
theorem Chart.positions {d : System D} (c : Chart d) (x : Plane) :
    Through c.1.2.2 x ↔ x ∈ c.axis '' Ioo 0 ((packing d).len c) :=
  through_coords c.axis c.unitSpeed.injective ((packing d).pos c)
    ((line_image c.ends.1).trans c.ends.2.symm) x

def parameter (d : System D) (u : State d) : ℝ :=
  ((chartOf d u).positions u.1.2.2 |>.mp (carrier_spec d u).2.2).choose
theorem parameter_spec (d : System D) (u : State d) :
    parameter d u ∈ Ioo 0 ((packing d).len (chartOf d u)) ∧
      (chartOf d u).axis (parameter d u) = u.1.2.2 :=
  ((chartOf d u).positions u.1.2.2 |>.mp (carrier_spec d u).2.2).choose_spec

def readState (d : System D) (v : (packing d).Input) : State d :=
  let c := v.1.1
  ⟨(c.1.1,c.1.2.1,c.axis v.1.2),c.1.2.2,c.2.1,c.2.2,(c.positions _).mpr ⟨v.1.2,v.2,rfl⟩⟩

theorem read_chart (d : System D) (v : (packing d).Input) :
    chartOf d (readState d v) = v.1.1 := by
  let c := v.1.1
  let u := readState d v
  have hc := (Alpha.jordanPieceTopology _ ((partition D c.1.1).jordan c.1.2.1)).2.2.2.2
  have ht : Through c.1.2.2 (c.axis v.1.2) := (c.positions _).mpr ⟨v.1.2,v.2,rfl⟩
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact (unique_maximal_of_through hc c.2.1 (carrier_spec d u).1 ht (carrier_spec d u).2.2.mem).symm

theorem read_parameter (d : System D) (v : (packing d).Input) :
    parameter d (readState d v) = v.1.2 := by
  have h := (parameter_spec d (readState d v)).2
  rw [read_chart] at h
  exact v.1.1.unitSpeed.injective h

def readEquiv (d : System D) : State d ≃ (packing d).Input where
  toFun := fun u => ⟨(chartOf d u,parameter d u),(parameter_spec d u).1⟩
  invFun := readState d
  left_inv := fun u => Subtype.ext (Prod.ext rfl (Prod.ext rfl (parameter_spec d u).2))
  right_inv := fun v => Subtype.ext (Prod.ext (read_chart d v) (read_parameter d v))

def encode (d : System D) (u : State d) : ℝ := (packing d).pack (readEquiv d u)
theorem encode_injective (d : System D) : Injective (encode d) :=
  (packing d).pack_injective.comp (readEquiv d).injective
theorem encode_range (d : System D) : range (encode d) = (packing d).space := by
  change range ((packing d).pack ∘ (readEquiv d)) = _
  rw [range_comp,(readEquiv d).surjective.range_eq,image_univ,(packing d).pack_range]
theorem encode_block (d : System D) (u : State d) : encode d u ∈ (packing d).block (chartOf d u) :=
  (packing d).in_block (readEquiv d u)
theorem encode_on_block (d : System D) (c : Chart d) (r : ℝ) (h : r ∈ (packing d).block c) :
    ∃ u : State d, encode d u = r ∧ chartOf d u = c ∧ u.1.1 = c.1.1 ∧ u.1.2.1 = c.1.2.1 ∧
      u.1.2.2 = c.axis (r - (packing d).off c) := by
  let t := r-(packing d).off c
  change (packing d).off c < r ∧ r < (packing d).off c + (packing d).len c at h
  have ht : t ∈ Ioo 0 ((packing d).len c) := ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
  let v : (packing d).Input := ⟨(c,t),ht⟩
  refine ⟨readState d v,?_,read_chart d v,rfl,rfl,rfl⟩
  change (packing d).pack ((readEquiv d) ((readEquiv d).symm v)) = _
  rw [Equiv.apply_symm_apply]
  change (packing d).off c + (r-(packing d).off c) = r
  ring

theorem encode_dist (d : System D) {u v : State d} (hc : chartOf d u = chartOf d v) :
    dist (encode d u) (encode d v) = dist u.1.2.2 v.1.2.2 := by
  change dist ((packing d).off (chartOf d u) + parameter d u)
    ((packing d).off (chartOf d v) + parameter d v) = _
  rw [hc,dist_add_left,← (parameter_spec d u).2,← (parameter_spec d v).2,hc,(chartOf d v).unitSpeed.dist_eq]

#print axioms readEquiv
#print axioms encode_range
#print axioms encode_dist
end RegularPolygonJordan.Dynamics
