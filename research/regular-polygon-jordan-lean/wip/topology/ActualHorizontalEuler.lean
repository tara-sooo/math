import RegularJordan.ActualHorizontalShape

/-! Per-component Euler equality for the actual two-tagged physical
residue. In the uncapped formula **no geometric certificate** is supplied;
all points, kept edges, rectangles and Old/Inner/Rim incidences are read
from the given three-Jordan-piece dissection. Identifying the outer tips
in pairs by their cap-gap intervals gives the paper's level formula. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Horizontal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool) (extra : Finset Plane)

instance finiteAll : Finite (All p b extra) := by
  letI : Finite ↥(marks d b extra) := fm d b extra
  exact Finite.of_injective (fun x : All p b extra => (⟨x.1,x.2.1⟩ : marks d b extra))
    (fun _ _ e => Subtype.ext (congrArg Subtype.val e))

instance finiteEndsRange : Finite ↥(range (Rect.coord p b)) := finite_range _

noncomputable local instance oldFintype : Fintype (Old p b extra) := Fintype.ofFinite _
noncomputable local instance innerFintype : Fintype (Rect.Interior p b) := Fintype.ofFinite _
noncomputable local instance rimFintype : Fintype (Rect.Rim p b) := Fintype.ofFinite _
noncomputable local instance rectFintype : Fintype (Rect.Selected p) := Fintype.ofFinite _

def chi : ℤ := (Nat.card (Vert p b extra) : ℤ) - Nat.card (Edge p b extra)
def localRes : ℤ :=
  ∑ x ∈ (Physical.sites (d.cuts b)).filter (fun z => z∈level p b), (resource (d.cuts b) x : ℤ)

theorem resource_sum : (∑ o : Old p b extra,(resource (d.cuts b) o.1.1 : ℤ))=localRes p b := by
  classical
  let K := (Physical.sites (d.cuts b)).filter (fun x=>x∈level p b)
  let emb : Old p b extra ↪ Plane := ⟨fun o=>o.1.1,fun _ _ e=>Subtype.ext (Subtype.ext e)⟩
  have sub : K ⊆ Finset.univ.map emb := by
    intro x hx
    obtain ⟨site,lv⟩ := Finset.mem_filter.mp hx
    let o : Old p b extra := ⟨⟨x,sitesM d b extra site,lv⟩,fun cut => (Rect.tip_location p b cut).2 site⟩
    exact Finset.mem_map.mpr ⟨o,Finset.mem_univ _,rfl⟩
  calc
    _ = ∑ x∈Finset.univ.map emb,(resource (d.cuts b) x:ℤ) := (Finset.sum_map _ _ _).symm
    _ = _ := by
      symm; apply Finset.sum_subset sub
      intro x hx hk
      obtain ⟨o,_,rfl⟩ := Finset.mem_map.mp hx
      have ns : emb o∉Physical.sites (d.cuts b) := fun h => hk (Finset.mem_filter.mpr ⟨h,o.1.2.2⟩)
      rw [resource_off_sites (partition D b) (d.cuts b) ns]; rfl

/-- No cap equivalence or bound on the shapes of the complement is used:
the geometric factor of two is present because a gap has two exterior trim
tips, not because the region was assumed to be a disk. -/
theorem level_before_gaps :
    2*(2*chi p b extra-(Nat.card (Rect.Selected p):ℤ)) =
      (Nat.card (Rect.Rim p b):ℤ)-2*localRes p b := by
  classical
  have hd := PhysicalEuler.degree_sum (start p b extra) (stop p b extra)
  change (∑ v : Old p b extra ⊕ (Rect.Interior p b ⊕ Rect.Rim p b), _) = _ at hd
  simp only [Fintype.sum_sum_type,vertex_original,vertex_inner,vertex_rim,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,resource_sum] at hd
  have ends := Rect.twice_rectangles p b
  simp only [Nat.card_eq_fintype_card] at ends
  have eq : 2*(Fintype.card (Rect.Selected p):ℤ)=2*Fintype.card (Rect.Interior p b)+Fintype.card (Rect.Rim p b) := by exact_mod_cast ends
  simp only [chi,Vert,PhysicalEuler.Vertex,Nat.card_eq_fintype_card,Fintype.card_sum,Nat.cast_add]
  linarith only [hd,eq]

/-- The only cap input is the genuine bijection between its outer trim
tips and the ends of the actual gap intervals. The rectangle incidences,
local pointwise degrees, label partition and original resource sum are
all generated, not required. -/
theorem level_with_gaps {Gap : Type*} [Finite Gap] (cap : Rect.Rim p b ≃ Gap × Bool) :
    2*chi p b extra-(Nat.card (Rect.Selected p):ℤ) = (Nat.card Gap:ℤ)-localRes p b := by
  classical
  letI := Fintype.ofFinite Gap
  obtain ⟨rect,_⟩ := Rect.component_ends p b
  have h := PhysicalEuler.level (start p b extra) (stop p b extra) (fun o => resource (d.cuts b) o.1.1)
    (vertex_original p b extra) (vertex_inner p b extra) (vertex_rim p b extra) rect cap
  rw [resource_sum] at h
  simpa only [chi,PhysicalEuler.chiH,Nat.card_eq_fintype_card] using h

#print axioms level_before_gaps
#print axioms level_with_gaps
end RegularJordan.ActualSlots.HLevel
