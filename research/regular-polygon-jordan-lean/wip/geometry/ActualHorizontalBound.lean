import RegularJordan.ActualHorizontalRank
import RegularJordan.ActualJordanEuler
import RegularJordan.ActualUncut

/-! A component of the actual trimmed dissection has Euler characteristic
at most one. At equality its vertical incidence multigraph is a tree, and
every *actual* connected horizontal region has cycle rank zero. Mere
classification as a "disk" is not assumed. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Incidence
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (extra : Bool → Finset Plane)

theorem vertical_budget :
    (Nat.card (Graph.Level p false):ℤ)+Nat.card (Graph.Level p true) ≤
      Nat.card (Rect.Selected p)+Nat.card (Graph.Whole p)+1 := by
  classical
  letI := Fintype.ofFinite (Graph.Vertex p)
  letI := Fintype.ofFinite (Graph.Edge p)
  have hh := connected_card (Graph.root p) (Graph.connected p)
  rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,Graph.edge_count] at hh
  change Nat.card (Graph.Level p false ⊕ Graph.Level p true) ≤ _ at hh
  rw [Nat.card_sum] at hh
  exact_mod_cast hh

theorem ranks_when_whole (h : 0<Nat.card (Graph.Whole p)) :
    1≤rankSum p false (extra false) ∧ 1≤rankSum p true (extra true) := by
  obtain ⟨w⟩ := (Nat.card_pos_iff.mp h).1
  exact ⟨rank_from_whole p false (extra false) w,rank_from_whole p true (extra true) w⟩

theorem incidence_bound (one : Nat.card (Graph.Whole p) ≤ 1) :
    (Nat.card (Graph.Edge p):ℤ) - Nat.card (Graph.Vertex p) + 1 ≤
      1-residualChi p extra := by
  have h := PhysicalEuler.incidence_rank (rect := (Nat.card (Rect.Selected p):ℤ)) (chi_rank p false (extra false)) (chi_rank p true (extra true))
    (rank_nonneg p false (extra false)) (rank_nonneg p true (extra true))
    (Nat.cast_nonneg (Nat.card (Graph.Whole p))) (by exact_mod_cast one)
    (fun e => ranks_when_whole p extra (by omega))
  unfold residualChi
  rw [Graph.edge_count]
  change (↑(Nat.card (Rect.Selected p)+Nat.card (Graph.Whole p)):ℤ) -
     Nat.card (Graph.Level p false ⊕ Graph.Level p true)+1≤_
  rw [Nat.card_sum,Nat.cast_add,Nat.cast_add]
  omega

theorem chi_le_one {m : Bool → Finset Plane} {b : Bool} (keep : Retains d m)
    (sides : Cap.Sides d m b) : residualChi p extra ≤ 1 := by
  have one := Cap.at_most_one_whole p keep sides
  have bnd := vertical_budget p
  have ib := incidence_bound p extra one
  change (Nat.card (Graph.Edge p):ℤ) - Nat.card (Graph.Level p false ⊕ Graph.Level p true)+1≤_ at ib
  rw [Graph.edge_count,Nat.card_sum,Nat.cast_add,Nat.cast_add] at ib
  omega

private theorem local_zero (b : Bool) (hr : rankSum p b (extra b)=0) (c : HComp p b (extra b)) : localRank c=0 := by
  classical
  letI : Fintype (HComp p b (extra b)) := Fintype.ofFinite _
  have h := Finset.single_le_sum (f:=fun a : HComp p b (extra b) => (localRank a:ℤ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ c)
  change (localRank c:ℤ)≤rankSum p b (extra b) at h
  omega

theorem forest_of_euler_one {m : Bool → Finset Plane} {b : Bool} (keep : Retains d m)
    (sides : Cap.Sides d m b) (he : residualChi p extra=1) :
    Nat.card (Graph.Whole p)=0 ∧
    (∀ t,∀ c : HComp p t (extra t),localRank c=0) ∧
    Nat.card (Graph.Edge p)+1=Nat.card (Graph.Vertex p) := by
  have one := Cap.at_most_one_whole p keep sides
  have vb := vertical_budget p
  have hs := chi_rank p false (extra false)
  have ht := chi_rank p true (extra true)
  have s := rank_nonneg p false (extra false)
  have t := rank_nonneg p true (extra true)
  change chi p false (extra false)+chi p true (extra true)-(Nat.card (Rect.Selected p):ℤ)=1 at he
  have none : Nat.card (Graph.Whole p)=0 := by
    by_contra h
    have ⟨_,_⟩ := ranks_when_whole p extra (Nat.pos_of_ne_zero h)
    omega
  refine ⟨none,?_,?_⟩
  · intro t c
    apply local_zero p extra t _ c
    cases t <;> omega
  · change Nat.card (Graph.Edge p)+1=Nat.card (Graph.Level p false ⊕ Graph.Level p true)
    rw [Graph.edge_count,Nat.card_sum]
    omega

/-- With nonnegative actual Euler class, an intact material circle on both
levels consumes enough rank that the connected *vertical* diagram is a
tree. In particular no nontrivial holonomy generator has to be considered
on this branch. -/
theorem whole_nonnegative_forest {m : Bool → Finset Plane} {b : Bool} (keep : Retains d m)
    (sides : Cap.Sides d m b) (nonneg : 0≤residualChi p extra)
    (whole : Nonempty (Graph.Whole p)) :
    Nat.card (Graph.Edge p)<Nat.card (Graph.Vertex p) := by
  have one := Cap.at_most_one_whole p keep sides
  obtain ⟨ls,lt⟩ := ranks_when_whole p extra (Nat.card_pos_iff.mpr ⟨whole,inferInstance⟩)
  have hs := chi_rank p false (extra false)
  have ht := chi_rank p true (extra true)
  change 0≤chi p false (extra false)+chi p true (extra true)-(Nat.card (Rect.Selected p):ℤ) at nonneg
  change Nat.card (Graph.Edge p)<Nat.card (Graph.Level p false ⊕ Graph.Level p true)
  rw [Graph.edge_count,Nat.card_sum]
  omega

#print axioms whole_nonnegative_forest
#print axioms chi_le_one
#print axioms forest_of_euler_one
end RegularJordan.ActualSlots.HLevel
