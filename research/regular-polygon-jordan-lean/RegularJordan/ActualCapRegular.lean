import RegularJordan.ActualRegularSides
import RegularJordan.ActualCapRim
import RegularJordan.ActualCapSideRange

/-! Choose the system once. The two original side subdivisions and
the two tours start from the same refined vertices used for counting.
No relation between the orientations of the two drawings is needed. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set
open scoped Classical
local notation "nxt" => PolygonDissection.ProblemStatement.next

structure RegularCaps (c u e v : ℂ) (m n : ℕ)
    {D : Dissection (RegularJordan.host c u m) (RegularJordan.host e v n) 3} (d : System D) where
  retained : Retains d (regularMarks c u e v m n)
  cover : Complete d
  source : ∀ i : Fin m, SideChain d false (vertex c u m i) (vertex c u m (nxt i))
  target : ∀ i : Fin n, SideChain d true (vertex e v n i) (vertex e v n (nxt i))
  start : ∀ b, Vertex0 d b
  start_tip : ∀ b, (start b).1 ∈ regularMarks c u e v m n b
  tour : ∀ b, PointedLayout d b (start b)

variable {c u e v : ℂ} {m n : ℕ}
variable {D : Dissection (RegularJordan.host c u m) (RegularJordan.host e v n) 3} {d : System D}

def RegularCaps.layout (R : RegularCaps c u e v m n d) (b : Bool) : Layout d b :=
  (R.tour b).toLayout

theorem RegularCaps.starts_at_tip (R : RegularCaps c u e v m n d) (b : Bool) :
    ∃ i, (tagged R.cover R.layout (regularMarks c u e v m n) b).head? = some (i, true) := by
  refine ⟨vertexColor (R.cover b) (R.start b), ?_⟩
  unfold tagged RegularCaps.layout
  rw [List.head?_map, (R.tour b).first]
  simp [siteLabel, R.start_tip]

private theorem regular_chains {X Y : Set Plane} {F : Dissection X Y 3} {s : System F}
    {b : Bool} (C : Complete s) (x : ℂ) {a : ℂ} {k : ℕ} (ha : a ≠ 0) (hk : 3 ≤ k)
    (hostEq : Dynamics.host X Y b = RegularJordan.host x a k)
    (tips : ∀ i, vertex x a k i ∈ refined s b) (i : Fin k) :
    Nonempty (SideChain s b (vertex x a k i) (vertex x a k (nxt i))) := by
  refine chain_exists (C b) ((vertex_injective x ha k).ne
    (PolygonDissection.SimplePolygonLocal.next_ne_self hk i).symm) ?_ (tips i) (tips _)
  unfold rim
  rw [hostEq, ActualRegularSides.rim_eq x ha hk]
  exact fun _ hx => mem_iUnion.mpr ⟨i, hx⟩

theorem regular_caps_exist (D : Dissection (RegularJordan.host c u m) (RegularJordan.host e v n) 3)
    (hu : u ≠ 0) (hv : v ≠ 0) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ s : System D, Nonempty (RegularCaps c u e v m n s) := by
  let M := regularMarks c u e v m n
  obtain ⟨s, keep⟩ := exists_marked_system (host_convex _ _ _) (host_convex _ _ _) D M
  have sides := ActualRegularSides.marked_sides c u e v hu hv hm hn s
  have C := complete_of_sides keep sides
  let tip (b : Bool) := (tips_equiv_marks keep (sides b) (regular_extreme c u e v m n b)).symm
  have srcTip (i : Fin m) : vertex c u m i ∈ refined s false :=
    (tip false ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩).1.2
  have dstTip (i : Fin n) : vertex e v n i ∈ refined s true :=
    (tip true ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩).1.2
  let first : ∀ b, ↥(M b)
    | false => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))⟩
    | true => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))⟩
  let start (b : Bool) := (tip b (first b)).1
  exact ⟨s, ⟨⟨keep, C,
    fun i => Classical.choice (regular_chains (b := false) C c hu hm rfl srcTip i),
    fun i => Classical.choice (regular_chains (b := true) C e hv hn rfl dstTip i),
    start, fun b => (tip b (first b)).2,
    fun b => Classical.choice (pointed_exists (C b) (start b))⟩⟩⟩

#print axioms RegularCaps.starts_at_tip
#print axioms regular_caps_exist
end RegularJordan.ActualSlots.Cap
