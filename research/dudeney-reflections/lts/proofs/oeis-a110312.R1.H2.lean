import OMAReductions.R_oeis_a110312_R1

-- Credit: @tara-sooo
-- One piece: the inscribed regular quadrilateral is a square.

namespace A110312Square

open Set Real OMA.S_oeis_a110312

private def diamond : Set P :=
  {x | -1 ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ 1 ∧
    -1 ≤ x 0 - x 1 ∧ x 0 - x 1 ≤ 1}

private def verts : Fin 4 → P :=
  ![!₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[0, -1]]

private def topTri : Fin 3 → P :=
  ![!₂[1, 0], !₂[0, 1], !₂[-1, 0]]

private def bottomTri : Fin 3 → P :=
  ![!₂[1, 0], !₂[0, -1], !₂[-1, 0]]

private theorem vertex_eq (i : Fin 4) : vertex 4 i = verts i := by
  fin_cases i
  · norm_num [vertex, verts]
  · norm_num [vertex, verts, show 2 * π / 4 = π / 2 by ring]
  · change !₂[Real.cos (2 * π * 2 / 4), Real.sin (2 * π * 2 / 4)] = !₂[-1, 0]
    rw [show 2 * π * 2 / 4 = π by ring, Real.cos_pi, Real.sin_pi]
  · change !₂[Real.cos (2 * π * 3 / 4), Real.sin (2 * π * 3 / 4)] = !₂[0, -1]
    rw [show 2 * π * 3 / 4 = π + π / 2 by ring, Real.cos_add, Real.sin_add]
    simp

private theorem lin (s : ℝ) : IsLinearMap ℝ (fun x : P => x 0 + s * x 1) where
  map_add := by
    intro x y
    change x 0 + y 0 + s * (x 1 + y 1) = _
    ring
  map_smul := by
    intro t x
    change t * x 0 + s * (t * x 1) = t * (x 0 + s * x 1)
    ring

private theorem diamond_convex : Convex ℝ diamond := by
  intro x hx y hy u v hu hv huv
  rcases hx with ⟨x0,x1,x2,x3⟩
  rcases hy with ⟨y0,y1,y2,y3⟩
  change -1 ≤ (u*x 0+v*y 0)+(u*x 1+v*y 1) ∧
    (u*x 0+v*y 0)+(u*x 1+v*y 1) ≤ 1 ∧
    -1 ≤ (u*x 0+v*y 0)-(u*x 1+v*y 1) ∧
    (u*x 0+v*y 0)-(u*x 1+v*y 1) ≤ 1
  exact ⟨by nlinarith [mul_nonneg hu (show 0 ≤ x 0+x 1+1 by linarith), mul_nonneg hv (show 0 ≤ y 0+y 1+1 by linarith)],
    by nlinarith [mul_nonneg hu (sub_nonneg.mpr x1), mul_nonneg hv (sub_nonneg.mpr y1)],
    by nlinarith [mul_nonneg hu (show 0 ≤ x 0-x 1+1 by linarith), mul_nonneg hv (show 0 ≤ y 0-y 1+1 by linarith)],
    by nlinarith [mul_nonneg hu (sub_nonneg.mpr x3), mul_nonneg hv (sub_nonneg.mpr y3)]⟩

private theorem diamond_closed : IsClosed diamond := by
  have c0 : Continuous (fun x : P => x 0) := PiLp.continuous_apply 2 _ 0
  have c1 : Continuous (fun x : P => x 1) := PiLp.continuous_apply 2 _ 1
  exact (isClosed_le continuous_const (c0.add c1)).inter
    ((isClosed_le (c0.add c1) continuous_const).inter
      ((isClosed_le continuous_const (c0.sub c1)).inter
        (isClosed_le (c0.sub c1) continuous_const)))

private theorem diamond_interior_nonempty : (interior diamond).Nonempty := by
  have c0 : Continuous (fun x : P => x 0) := PiLp.continuous_apply 2 _ 0
  have c1 : Continuous (fun x : P => x 1) := PiLp.continuous_apply 2 _ 1
  let U : Set P := {x | -1 < x 0 + x 1 ∧ x 0 + x 1 < 1 ∧
    -1 < x 0 - x 1 ∧ x 0 - x 1 < 1}
  have ho : IsOpen U := (isOpen_lt continuous_const (c0.add c1)).inter
    ((isOpen_lt (c0.add c1) continuous_const).inter
      ((isOpen_lt continuous_const (c0.sub c1)).inter
        (isOpen_lt (c0.sub c1) continuous_const)))
  have hs : U ⊆ diamond := by
    intro x hx
    rcases hx with ⟨a,b,c,d⟩
    exact ⟨a.le,b.le,c.le,d.le⟩
  exact ⟨0, interior_maximal hs ho (by norm_num [U])⟩

private theorem diamond_compl_connected : IsConnected diamondᶜ := by
  let A : Set P := {x | 1 < x 0 + x 1}
  let B : Set P := {x | 1 < x 0 - x 1}
  let C : Set P := {x | x 0 + x 1 < -1}
  let D : Set P := {x | x 0 - x 1 < -1}
  have hA : Convex ℝ A := by simpa [A] using convex_halfSpace_gt (lin 1) 1
  have hB : Convex ℝ B := by
    simpa [B, sub_eq_add_neg] using convex_halfSpace_gt (lin (-1)) 1
  have hC : Convex ℝ C := by simpa [C] using convex_halfSpace_lt (lin 1) (-1)
  have hD : Convex ℝ D := by
    simpa [D, sub_eq_add_neg] using convex_halfSpace_lt (lin (-1)) (-1)
  have ab : (A ∩ B).Nonempty := ⟨!₂[2,0], by norm_num [A,B]⟩
  have hab : IsConnected (A ∪ B) :=
    IsConnected.union ab (hA.isConnected ⟨!₂[2,0], by norm_num [A]⟩)
      (hB.isConnected ⟨!₂[2,0], by norm_num [B]⟩)
  have hc : IsConnected ((A ∪ B) ∪ C) :=
    IsConnected.union ⟨!₂[0,-2], Or.inr (by norm_num [B]), by norm_num [C]⟩
      hab (hC.isConnected ⟨!₂[-2,0], by norm_num [C]⟩)
  have hd : IsConnected (((A ∪ B) ∪ C) ∪ D) :=
    IsConnected.union ⟨!₂[-2,0], Or.inr (by norm_num [C]), by norm_num [D]⟩
      hc (hD.isConnected ⟨!₂[-2,0], by norm_num [D]⟩)
  have he : diamondᶜ = (((A ∪ B) ∪ C) ∪ D) := by
    ext x
    simp only [diamond,A,B,C,D,mem_compl_iff,mem_ofPred_eq,mem_union]
    rw [not_and_or, not_and_or, not_and_or]
    simp only [not_le]
    tauto
  rw [he]
  exact hd

private theorem top_cover {x : P} (hx : x ∈ diamond) (hy : 0 ≤ x 1) :
    x ∈ convexHull ℝ (range topTri) := by
  rcases hx with ⟨h0,h1,h2,h3⟩
  let w : Fin 3 → ℝ := ![(1 - x 1 + x 0)/2, x 1, (1 - x 1 - x 0)/2]
  apply mem_convexHull_of_exists_fintype w topTri
  · intro i
    fin_cases i <;> simp [w] <;> linarith
  · simp [w, Fin.sum_univ_succ] <;> ring
  · intro i
    exact ⟨i,rfl⟩
  · apply PiLp.ext
    intro i
    fin_cases i <;> simp [w,topTri,Fin.sum_univ_succ,smul_eq_mul] <;> ring

private theorem bottom_cover {x : P} (hx : x ∈ diamond) (hy : x 1 ≤ 0) :
    x ∈ convexHull ℝ (range bottomTri) := by
  rcases hx with ⟨h0,h1,h2,h3⟩
  let w : Fin 3 → ℝ := ![(1 + x 1 + x 0)/2, -x 1, (1 + x 1 - x 0)/2]
  apply mem_convexHull_of_exists_fintype w bottomTri
  · intro i
    fin_cases i <;> simp [w] <;> linarith
  · simp [w, Fin.sum_univ_succ] <;> ring
  · intro i
    exact ⟨i,rfl⟩
  · apply PiLp.ext
    intro i
    fin_cases i <;> simp [w,bottomTri,Fin.sum_univ_succ,smul_eq_mul] <;> ring

private theorem top_subset : convexHull ℝ (range topTri) ⊆ diamond := by
  apply convexHull_min _ diamond_convex
  rintro x ⟨i,rfl⟩
  fin_cases i <;> norm_num [topTri,diamond]

private theorem bottom_subset : convexHull ℝ (range bottomTri) ⊆ diamond := by
  apply convexHull_min _ diamond_convex
  rintro x ⟨i,rfl⟩
  fin_cases i <;> norm_num [bottomTri,diamond]

private theorem diamond_piece : IsPolygonalPiece diamond := by
  classical
  refine ⟨?_, ?_, diamond_convex.interior.isConnected diamond_interior_nonempty,
    diamond_compl_connected⟩
  · refine ⟨{topTri,bottomTri}, ?_⟩
    ext x
    simp only [mem_iUnion,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hx
      by_cases h : 0 ≤ x 1
      · exact ⟨topTri, Or.inl rfl, top_cover hx h⟩
      · exact ⟨bottomTri, Or.inr rfl, bottom_cover hx (le_of_not_ge h)⟩
    · rintro ⟨t,ht,hx⟩
      rcases ht with rfl | rfl
      · exact top_subset hx
      · exact bottom_subset hx
  · rw [diamond_convex.closure_interior_eq_closure_of_nonempty_interior
      diamond_interior_nonempty, diamond_closed.closure_eq]

private theorem regular_four : regularPolygon 4 = diamond := by
  unfold regularPolygon
  have hr : (range (fun j : Fin 4 => vertex 4 j)) = range verts := by
    congr 1
    funext i
    exact vertex_eq i
  rw [hr]
  apply Subset.antisymm
  · apply convexHull_min _ diamond_convex
    rintro x ⟨i,rfl⟩
    fin_cases i <;> norm_num [verts,diamond]
  · intro x hx
    by_cases h : 0 ≤ x 1
    · apply convexHull_mono (t := range verts) _ (top_cover hx h)
      rintro y ⟨i,rfl⟩
      fin_cases i
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · apply convexHull_mono (t := range verts) _ (bottom_cover hx (le_of_not_ge h))
      rintro y ⟨i,rfl⟩
      fin_cases i
      · exact ⟨0,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨2,rfl⟩

private noncomputable def c : ℝ := Real.sqrt 2 / 2

private theorem c_pos : 0 < c := by
  unfold c
  positivity

private theorem c_sq : 2 * c^2 = 1 := by
  unfold c
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

private noncomputable def move : P ≃ᵢ P where
  toEquiv := {
    toFun := fun x => !₂[c*(x 0+x 1+1),c*(x 0-x 1+1)]
    invFun := fun y => !₂[c*(y 0+y 1)-1,c*(y 0-y 1)]
    left_inv := by
      intro x
      apply PiLp.ext
      intro i
      fin_cases i
      · change c*(c*(x 0+x 1+1)+c*(x 0-x 1+1))-1 = x 0
        calc
          _ = (2*c^2)*(x 0+1)-1 := by ring
          _ = _ := by rw [c_sq]; ring
      · change c*(c*(x 0+x 1+1)-c*(x 0-x 1+1)) = x 1
        calc
          _ = (2*c^2)*x 1 := by ring
          _ = _ := by rw [c_sq,one_mul]
    right_inv := by
      intro y
      apply PiLp.ext
      intro i
      fin_cases i
      · change c*(c*(y 0+y 1)-1+c*(y 0-y 1)+1) = y 0
        calc
          _ = (2*c^2)*y 0 := by ring
          _ = _ := by rw [c_sq,one_mul]
      · change c*(c*(y 0+y 1)-1-c*(y 0-y 1)+1) = y 1
        calc
          _ = (2*c^2)*y 1 := by ring
          _ = _ := by rw [c_sq,one_mul] }
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    have h : dist (!₂[c*(x 0+x 1+1),c*(x 0-x 1+1)] : P)
        (!₂[c*(y 0+y 1+1),c*(y 0-y 1+1)] : P) ^ 2 = dist x y ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
      simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
      change (c*(x 0+x 1+1)-c*(y 0+y 1+1))^2 +
        (c*(x 0-x 1+1)-c*(y 0-y 1+1))^2 =
        (x 0-y 0)^2+(x 1-y 1)^2
      calc
        _ = (2*c^2)*((x 0-y 0)^2+(x 1-y 1)^2) := by ring
        _ = _ := by rw [c_sq,one_mul]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h' | h'
    · exact h'
    · linarith [dist_nonneg (x := (!₂[c*(x 0+x 1+1),c*(x 0-x 1+1)] : P))
          (y := (!₂[c*(y 0+y 1+1),c*(y 0-y 1+1)] : P)), dist_nonneg (x := x) (y := y)]

private theorem move_image : move '' diamond = square (2*c) := by
  have he (x : P) : move x ∈ square (2*c) ↔ x ∈ diamond := by
    change (0 ≤ c*(x 0+x 1+1) ∧ c*(x 0+x 1+1) ≤ 2*c ∧
      0 ≤ c*(x 0-x 1+1) ∧ c*(x 0-x 1+1) ≤ 2*c) ↔ _
    rw [show 2*c = c*2 by ring]
    simp only [mul_nonneg_iff_of_pos_left c_pos, mul_le_mul_left_of_pos c_pos, diamond, mem_ofPred_eq]
    constructor <;> intro h <;> rcases h with ⟨h0,h1,h2,h3⟩ <;>
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (he x).2 hx
  · intro hy
    obtain ⟨x,rfl⟩ := move.surjective y
    exact ⟨x,(he x).1 hy,rfl⟩

private theorem one_piece : DissectsInto (regularPolygon 4) (square (2*c)) 1 := by
  rw [regular_four]
  refine ⟨fun _ => diamond, fun _ => move, fun _ => diamond_piece, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨0,hx⟩⟩
  · intro i j h
    exact (h (Subsingleton.elim i j)).elim
  · rw [← move_image]
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨0,hx⟩⟩
  · intro i j h
    exact (h (Subsingleton.elim i j)).elim

theorem result : a 4 = 1 := by
  unfold a
  let S : Set ℕ := {k | ∃ s : ℝ, 0 < s ∧ DissectsInto (regularPolygon 4) (square s) k}
  change sInf S = 1
  have h1 : 1 ∈ S := ⟨2*c, by linarith [c_pos], one_piece⟩
  have hl : ∀ k ∈ S, 1 ≤ k := by
    intro k hk
    by_contra! hn
    have hz : k = 0 := by omega
    subst k
    obtain ⟨s,hs,p,g,hp,hA,hdA,hB,hdB⟩ := hk
    have he : regularPolygon 4 = ∅ := by simpa using hA.symm
    have hv : vertex 4 0 ∈ regularPolygon 4 := subset_convexHull ℝ _ ⟨(0 : Fin 4),rfl⟩
    rw [he] at hv
    exact hv
  exact le_antisymm (csInf_le' h1) (le_csInf ⟨1,h1⟩ hl)

end A110312Square

theorem OMA.solution : OMA.R_oeis_a110312_R1.H2 := A110312Square.result
