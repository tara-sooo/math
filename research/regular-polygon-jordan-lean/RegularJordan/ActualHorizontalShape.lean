import RegularJordan.ActualHorizontalTiling
import RegularJordan.ActualHorizontalCount
/-! The actual trimmed horizontal graph for each genuine residual component
has a canonical coordinate for every vertex. Only the labels old / inner tip /
rim tip are bookkeeping; the edges are precisely the true closed arcs which
are wholly in the named component on the specified host. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open Horizontal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

def marks (d : System D) (b : Bool) (extra : Finset Plane) : Set Plane :=
  (Physical.sites (d.cuts b) : Set Plane) ∪ tips d b ∪ extra
theorem fm (d : System D) (b : Bool) (extra : Finset Plane) : (marks d b extra).Finite :=
  (((Physical.sites (d.cuts b)).finite_toSet).union (finite_range _)).union extra.finite_toSet
theorem sitesM (d : System D) (b : Bool) (extra : Finset Plane) :
    (Physical.sites (d.cuts b) : Set Plane) ⊆ marks d b extra :=
  subset_union_left.trans subset_union_left
theorem endsM (d : System D) (b : Bool) (extra : Finset Plane) : tips d b ⊆ marks d b extra :=
  subset_union_right.trans subset_union_left

structure Full (d : System D) (b : Bool) (extra : Finset Plane) where
  n : ℕ
  m : ℕ
  k : ℕ
  grid : Mesh (skeleton D b) (marks d b extra) (Fin n ⊕ (Fin m ⊕ Fin k))
  counts : ∀ x∈marks d b extra, x∈skeleton D b → mass grid x=2+resource (d.cuts b) x

def full (d : System D) (b : Bool) (extra : Finset Plane) : Full d b extra := Classical.choice (by
  obtain ⟨n,m,k,g,c⟩ := actual_mesh (partition D b)
    ((partition D b).jordan_of_convex (d.convex b)) (d.cuts b) _ (fm d b extra) (sitesM d b extra)
  exact ⟨⟨n,m,k,g,c⟩⟩)

variable (p : Pieces d) (b : Bool) (extra : Finset Plane)
abbrev All := {x : Plane // x∈marks d b extra ∧ x∈level p b}
abbrev Old := {x : All p b extra // x.1∉range (Rect.coord p b)}
abbrev Vert := PhysicalEuler.Vertex (Old p b extra) (Rect.Interior p b) (Rect.Rim p b)

theorem cut_in {x : Plane} (hc : x∈range (Rect.coord p b)) : x∈marks d b extra ∧ x∈level p b := by
  obtain ⟨tip,lv⟩ := (component_tips p b _).mp hc
  exact ⟨endsM d b extra tip,lv⟩

/-- Exact coordinate-preserving bijection between actual retained physical
plane points and the three summands occurring in the Euler statement. -/
def coordinates : Vert p b extra ≃ All p b extra where
  toFun
    | .inl o => o.1
    | .inr (.inl z) => ⟨z.1.1,cut_in p b extra z.1.2⟩
    | .inr (.inr z) => ⟨z.1.1,cut_in p b extra z.1.2⟩
  invFun x := if c : x.1∈range (Rect.coord p b) then
    if r : x.1∈frontier (Dynamics.host X Y b) then .inr (.inr ⟨⟨x.1,c⟩,r⟩)
    else .inr (.inl ⟨⟨x.1,c⟩,r⟩)
    else .inl ⟨x,c⟩
  left_inv v := by
    rcases v with o|z
    · simp [o.2]
    · rcases z with z|z
      · simp [z.1.2,z.2]
      · simp [z.1.2,z.2]
  right_inv x := by
    dsimp only
    split_ifs <;> rfl

def shape := (full d b extra).grid
theorem tiled : Tiled (shape b extra (d:=d)) (level p b) := tile_level (shape b extra (d:=d)) (fm d b extra) (sitesM d b extra) (endsM d b extra) p
abbrev Edge := Kept (shape b extra (d:=d)) (level p b)
def graph := submesh (shape b extra (d:=d)) (tiled p b extra)

def point (v : Vert p b extra) := (coordinates p b extra v).val
theorem point_injective : Injective (point p b extra) := Subtype.val_injective.comp (coordinates p b extra).injective
def start (e : Edge p b extra) : Vert p b extra :=
  (coordinates p b extra).symm ⟨((graph p b extra).edge e).start,((graph p b extra).ends e).1,
    (graph p b extra).sub e (Alpha.arc_start_mem _)⟩
def stop (e : Edge p b extra) : Vert p b extra :=
  (coordinates p b extra).symm ⟨((graph p b extra).edge e).finish,((graph p b extra).ends e).2,
    (graph p b extra).sub e (Alpha.arc_finish_mem _)⟩
theorem start_pos (e : Edge p b extra) : point p b extra (start p b extra e)=((graph p b extra).edge e).start :=
  congrArg Subtype.val ((coordinates p b extra).apply_symm_apply _)
theorem stop_pos (e : Edge p b extra) : point p b extra (stop p b extra e)=((graph p b extra).edge e).finish :=
  congrArg Subtype.val ((coordinates p b extra).apply_symm_apply _)

theorem degree_eq (v : Vert p b extra) :
    PhysicalEuler.degree (start p b extra) (stop p b extra) v=(mass (graph p b extra) (point p b extra v):ℤ) :=
  endpoint_degree (graph p b extra) _ (point_injective p b extra) _ _ (start_pos p b extra) (stop_pos p b extra)
    v ((coordinates p b extra) v).2.1

theorem vertex_original (o : Old p b extra) :
    PhysicalEuler.degree (start p b extra) (stop p b extra) (.inl o) = 2+(resource (d.cuts b) o.1.1 : ℤ) := by
  rw [degree_eq]
  change (mass (submesh (shape b extra (d:=d)) (tiled p b extra)) o.1.1:ℤ)=_
  rw [mass_all _ _ (old_full _ (fm d b extra) (sitesM d b extra) (endsM d b extra) p o.1.2.2 o.2)]
  have inside : o.1.1∈skeleton D b := by
    obtain ⟨q,_,hq⟩ := (in_level p b _).mp o.1.2.2
    exact Or.inr (mem_iUnion.mpr ⟨q.1,placed_frontier b q hq⟩)
  exact_mod_cast (full d b extra).counts _ o.1.2.1 inside

theorem degree_at_trim {v : Vert p b extra} (hv : point p b extra v∈range (Rect.coord p b)) :
    PhysicalEuler.degree (start p b extra) (stop p b extra) v=1 := by
  rw [degree_eq]
  let x := point p b extra v
  have h := cut_in p b extra hv
  have sub : x∈skeleton D b := by
    obtain ⟨q,_,hq⟩ := (in_level p b _).mp h.2
    exact Or.inr (mem_iUnion.mpr ⟨q.1,placed_frontier b q hq⟩)
  have c := (full d b extra).counts x h.1 sub
  rw [resource_off_sites (partition D b) (d.cuts b) (Rect.tip_location p b hv).2,add_zero] at c
  exact_mod_cast mass_leaf _ (tiled p b extra) c
    (cut_both _ (fm d b extra) (sitesM d b extra) (endsM d b extra) p hv)

theorem vertex_inner (i : Rect.Interior p b) :
    PhysicalEuler.degree (start p b extra) (stop p b extra) (.inr (.inl i))=1 :=
  degree_at_trim p b extra i.1.2
theorem vertex_rim (i : Rect.Rim p b) :
    PhysicalEuler.degree (start p b extra) (stop p b extra) (.inr (.inr i))=1 :=
  degree_at_trim p b extra i.1.2

#print axioms vertex_original
#print axioms vertex_inner
#print axioms vertex_rim
end RegularJordan.ActualSlots.HLevel
