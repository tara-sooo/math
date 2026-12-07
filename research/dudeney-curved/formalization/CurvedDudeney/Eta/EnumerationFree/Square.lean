import CurvedDudeney.Eta.EnumerationFree.Vertex

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Eta
open Set

/-- Each of the four oriented half-perimeters runs from a corner to its
opposite corner, through exactly one intermediate corner. -/
def halfPath (s : ℝ) (j : Fin 4) (t : ℝ) : Plane :=
  let u := min t s
  let v := max (t-s) 0
  if j.val=0 then point u v
  else if j.val=1 then point (s-v) u
  else if j.val=2 then point (s-u) (s-v)
  else point v (s-u)

theorem halfPath_continuous (s : ℝ) (j : Fin 4) : Continuous (halfPath s j) := by
  fin_cases j <;> unfold halfPath <;> norm_num <;>
    exact point_continuous (by fun_prop) (by fun_prop)

/-- A point of a square with an extremal coordinate lies on its actual
frontier. Perturbing that coordinate proves non-interiority. -/
theorem square_edge_frontier {s : ℝ} {p : Plane}
    (hp : p∈square s)
    (he : p 0=0 ∨ p 0=s ∨ p 1=0 ∨ p 1=s) : p∈frontier (square s) := by
  refine ⟨subset_closure hp,?_⟩
  intro hI
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hI
  have hnear (q : Plane) (hd : dist q p ^ 2=(ε/2)^2) : q∈square s := by
    have heq : dist q p=ε/2 :=
      nonneg_eq_of_sq_eq dist_nonneg (by positivity) hd
    exact interior_subset (hball (Metric.mem_ball.mpr (by linarith)))
  rcases he with h0 | h0 | h1 | h1
  · have hq := hnear (point (p 0-ε/2) (p 1)) (by
      rw [plane_dist_sq,point_zero,point_one]; ring)
    change 0 ≤ point (p 0-ε/2) (p 1) 0 ∧ _ at hq
    have hc := hq.1
    simp only [point_zero] at hc
    linarith
  · have hq := hnear (point (p 0+ε/2) (p 1)) (by
      rw [plane_dist_sq,point_zero,point_one]; ring)
    change 0 ≤ point (p 0+ε/2) (p 1) 0 ∧ point (p 0+ε/2) (p 1) 0 ≤ s ∧ _ at hq
    have hc := hq.2.1
    simp only [point_zero] at hc
    linarith
  · have hq := hnear (point (p 0) (p 1-ε/2)) (by
      rw [plane_dist_sq,point_zero,point_one]; ring)
    change 0 ≤ point (p 0) (p 1-ε/2) 0 ∧ point (p 0) (p 1-ε/2) 0 ≤ s ∧
      0 ≤ point (p 0) (p 1-ε/2) 1 ∧ _ at hq
    have hc := hq.2.2.1
    simp only [point_one] at hc
    linarith
  · have hq := hnear (point (p 0) (p 1+ε/2)) (by
      rw [plane_dist_sq,point_zero,point_one]; ring)
    change 0 ≤ point (p 0) (p 1+ε/2) 0 ∧ point (p 0) (p 1+ε/2) 0 ≤ s ∧
      0 ≤ point (p 0) (p 1+ε/2) 1 ∧ point (p 0) (p 1+ε/2) 1 ≤ s at hq
    have hc := hq.2.2.2
    simp only [point_one] at hc
    linarith

theorem halfPath_frontier (s : ℝ) (hs : 0<s) (j : Fin 4) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 2*s) : halfPath s j t∈frontier (square s) := by
  have hu0 : 0 ≤ min t s := le_min ht0 hs.le
  have hu1 : min t s ≤ s := min_le_right _ _
  have hv0 : 0 ≤ max (t-s) 0 := le_max_right _ _
  have hv1 : max (t-s) 0 ≤ s := max_le (by linarith) hs.le
  have he : min t s=s ∨ max (t-s) 0=0 := by
    rcases le_total t s with h | h
    · exact Or.inr (max_eq_right (by linarith))
    · exact Or.inl (min_eq_right h)
  apply square_edge_frontier
  · fin_cases j <;> norm_num [halfPath,square]
    all_goals repeat' apply And.intro
    all_goals linarith
  · fin_cases j <;> rcases he with H | H <;> norm_num [halfPath,H]

theorem halfPath_end_dist (s : ℝ) (hs : 0<s) (j : Fin 4) :
    dist (halfPath s j 0) (halfPath s j (2*s))^2=2*s^2 := by
  have h0 : min (0:ℝ) s=0 := min_eq_left hs.le
  have h1 : max (0-s) 0=0 := max_eq_right (by linarith)
  have h2 : min (2*s) s=s := min_eq_right (by linarith)
  have h3 : max (2*s-s) 0=s := by
    rw [max_eq_left (by linarith)]
    ring
  rw [plane_dist_sq]
  fin_cases j <;> norm_num [halfPath,h0,h1,h2,h3] <;> ring

/-- Coordinates of an open half-perimeter. The intermediate vertex
is included, but both antipodal endpoints are excluded. -/
def halfRegion (s : ℝ) (j : Fin 4) (p : Plane) : Prop :=
  if j.val=0 then
    (p 1=0 ∧ 0<p 0 ∧ p 0 ≤ s) ∨ (p 0=s ∧ 0 ≤ p 1 ∧ p 1<s)
  else if j.val=1 then
    (p 0=s ∧ 0<p 1 ∧ p 1 ≤ s) ∨ (p 1=s ∧ 0<p 0 ∧ p 0 ≤ s)
  else if j.val=2 then
    (p 1=s ∧ 0 ≤ p 0 ∧ p 0<s) ∨ (p 0=0 ∧ 0<p 1 ∧ p 1 ≤ s)
  else
    (p 0=0 ∧ 0 ≤ p 1 ∧ p 1<s) ∨ (p 1=0 ∧ 0 ≤ p 0 ∧ p 0<s)

theorem halfPath_open_region (s : ℝ) (j : Fin 4) (t : ℝ)
    (ht0 : 0<t) (ht1 : t<2*s) : halfRegion s j (halfPath s j t) := by
  by_cases ht : t ≤ s
  · have hu : min t s=t := min_eq_left ht
    have hv : max (t-s) 0=0 := max_eq_right (by linarith)
    fin_cases j <;> norm_num [halfPath,halfRegion,hu,hv] <;>
      (first | (left; constructor <;> linarith) | (constructor <;> linarith) | linarith)
  · have hu : min t s=s := min_eq_right (le_of_not_ge ht)
    have hv : max (t-s) 0=t-s := max_eq_left (by linarith)
    fin_cases j <;> norm_num [halfPath,halfRegion,hu,hv] <;>
      (first | (right; constructor <;> linarith) | (constructor <;> linarith) | linarith)

theorem half02_disjoint {s : ℝ} (hs : 0<s) (p : Plane) :
    ¬ (halfRegion s 0 p ∧ halfRegion s 2 p) := by
  intro ⟨h0,h2⟩
  norm_num [halfRegion] at h0 h2
  rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2 <;>
    rcases h0 with ⟨a,b,c⟩ <;> rcases h2 with ⟨d,e,f⟩ <;> linarith

theorem half13_disjoint {s : ℝ} (hs : 0<s) (p : Plane) :
    ¬ (halfRegion s 1 p ∧ halfRegion s 3 p) := by
  intro ⟨h1,h3⟩
  norm_num [halfRegion] at h1 h3
  rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;>
    rcases h1 with ⟨a,b,c⟩ <;> rcases h3 with ⟨d,e,f⟩ <;> linarith

theorem half01_right {s : ℝ} (hs : 0<s) {p : Plane}
    (h0 : halfRegion s 0 p) (h1 : halfRegion s 1 p) :
    p 0=s ∧ 0<p 1 ∧ p 1<s := by
  norm_num [halfRegion] at h0 h1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h0 with ⟨a,b,c⟩ <;> rcases h1 with ⟨d,e,f⟩ <;>
    exact ⟨by linarith,by linarith,by linarith⟩

theorem half12_top {s : ℝ} (hs : 0<s) {p : Plane}
    (h1 : halfRegion s 1 p) (h2 : halfRegion s 2 p) :
    p 1=s ∧ 0<p 0 ∧ p 0<s := by
  norm_num [halfRegion] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h1 with ⟨a,b,c⟩ <;> rcases h2 with ⟨d,e,f⟩ <;>
    exact ⟨by linarith,by linarith,by linarith⟩

theorem half23_left {s : ℝ} (hs : 0<s) {p : Plane}
    (h2 : halfRegion s 2 p) (h3 : halfRegion s 3 p) :
    p 0=0 ∧ 0<p 1 ∧ p 1<s := by
  norm_num [halfRegion] at h2 h3
  rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases h2 with ⟨a,b,c⟩ <;> rcases h3 with ⟨d,e,f⟩ <;>
    exact ⟨by linarith,by linarith,by linarith⟩

theorem half30_bottom {s : ℝ} (hs : 0<s) {p : Plane}
    (h3 : halfRegion s 3 p) (h0 : halfRegion s 0 p) :
    p 1=0 ∧ 0<p 0 ∧ p 0<s := by
  norm_num [halfRegion] at h3 h0
  rcases h3 with h3 | h3 <;> rcases h0 with h0 | h0 <;>
    rcases h3 with ⟨a,b,c⟩ <;> rcases h0 with ⟨d,e,f⟩ <;>
    exact ⟨by linarith,by linarith,by linarith⟩

theorem not_corner_of_open_x {p : Plane}
    (h0 : 0<p 0) (h1 : p 0<equalAreaSide) : ¬ OuterCorner .target p := by
  intro H
  change (p 0=0 ∨ p 0=equalAreaSide) ∧ _ at H
  rcases H.1 with H | H <;> linarith

theorem not_corner_of_open_y {p : Plane}
    (h0 : 0<p 1) (h1 : p 1<equalAreaSide) : ¬ OuterCorner .target p := by
  intro H
  change _ ∧ (p 1=0 ∨ p 1=equalAreaSide) at H
  rcases H.2 with H | H <;> linarith

/-- Two points meeting all four open antipodal paths must occupy
opposite open sides. The argument uses the two disjoint pairs
(0,2) and (1,3), not a search through configurations. -/
theorem two_points_hit_halves (x y : Plane)
    (H : ∀ j : Fin 4, halfRegion equalAreaSide j x ∨ halfRegion equalAreaSide j y) :
    ¬ OuterCorner .target x ∧ ¬ OuterCorner .target y ∧
    ((x 1=0 ∧ y 1=equalAreaSide) ∨
      (y 1=0 ∧ x 1=equalAreaSide) ∨
      (x 0=0 ∧ y 0=equalAreaSide) ∨
      (y 0=0 ∧ x 0=equalAreaSide)) := by
  have hs : 0<equalAreaSide := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))
  rcases H 0 with hx0 | hy0
  · have hy2 := (H 2).resolve_left (fun hx2 => half02_disjoint hs x ⟨hx0,hx2⟩)
    rcases H 1 with hx1 | hy1
    · have hy3 := (H 3).resolve_left (fun hx3 => half13_disjoint hs x ⟨hx1,hx3⟩)
      obtain ⟨hxa,hxb,hxc⟩ := half01_right hs hx0 hx1
      obtain ⟨hya,hyb,hyc⟩ := half23_left hs hy2 hy3
      exact ⟨not_corner_of_open_y hxb hxc,not_corner_of_open_y hyb hyc,
        Or.inr (Or.inr (Or.inr ⟨hya,hxa⟩))⟩
    · have hx3 := (H 3).resolve_right (fun hy3 => half13_disjoint hs y ⟨hy1,hy3⟩)
      obtain ⟨hxa,hxb,hxc⟩ := half30_bottom hs hx3 hx0
      obtain ⟨hya,hyb,hyc⟩ := half12_top hs hy1 hy2
      exact ⟨not_corner_of_open_x hxb hxc,not_corner_of_open_x hyb hyc,
        Or.inl ⟨hxa,hya⟩⟩
  · have hx2 := (H 2).resolve_right (fun hy2 => half02_disjoint hs y ⟨hy0,hy2⟩)
    rcases H 1 with hx1 | hy1
    · have hy3 := (H 3).resolve_left (fun hx3 => half13_disjoint hs x ⟨hx1,hx3⟩)
      obtain ⟨hxa,hxb,hxc⟩ := half12_top hs hx1 hx2
      obtain ⟨hya,hyb,hyc⟩ := half30_bottom hs hy3 hy0
      exact ⟨not_corner_of_open_x hxb hxc,not_corner_of_open_x hyb hyc,
        Or.inr (Or.inl ⟨hya,hxa⟩)⟩
    · have hx3 := (H 3).resolve_right (fun hy3 => half13_disjoint hs y ⟨hy1,hy3⟩)
      obtain ⟨hxa,hxb,hxc⟩ := half23_left hs hx2 hx3
      obtain ⟨hya,hyb,hyc⟩ := half01_right hs hy0 hy1
      exact ⟨not_corner_of_open_y hxb hxc,not_corner_of_open_y hyb hyc,
        Or.inr (Or.inr (Or.inl ⟨hxa,hya⟩))⟩

/-- Every open antipodal path must contain a true exterior junction.
Otherwise the whole path has one owner and its closure contains the
two opposite square vertices. -/
theorem halfPath_has_junction (D : Three) (j : Fin 4) :
    ∃ p : Plane, ExteriorJunction D .target p ∧ halfRegion equalAreaSide j p := by
  let s := equalAreaSide
  have hs : 0<s := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))
  let f := halfPath s j
  let U := f '' Ioo (0:ℝ) (2*s)
  have hf : Continuous f := halfPath_continuous s j
  have hc : IsConnected U := (isConnected_Ioo (by positivity : (0:ℝ)<2*s)).image f hf.continuousOn
  have hsub : U ⊆ frontier (outerRegion .target) := by
    rintro _ ⟨t,ht,rfl⟩
    exact halfPath_frontier s hs j t ht.1.le ht.2.le
  by_contra H
  have hn : ∀ p∈U, ¬ ExteriorJunction D .target p := by
    intro p hp hj
    obtain ⟨t,ht,rfl⟩ := hp
    exact H ⟨f t,hj,halfPath_open_region s j t ht.1 ht.2⟩
  obtain ⟨i,hi⟩ := Alpha.outer_arc_one_owner hc hsub hn
  have hclosed := (Alpha.placedClosed D .target i).preimage hf
  have hpre : Ioo (0:ℝ) (2*s) ⊆ f ⁻¹' D.placed .target i := by
    intro t ht
    exact hi ⟨t,ht,rfl⟩
  have hcl := closure_minimal hpre hclosed
  rw [closure_Ioo (ne_of_lt (show (0:ℝ)<2*s by positivity))] at hcl
  have hp : f 0∈D.placed .target i := hcl ⟨le_rfl,by positivity⟩
  have hq : f (2*s)∈D.placed .target i := hcl ⟨by positivity,le_rfl⟩
  exact noOppositeSquareCorners D i _ _ hp hq (halfPath_end_dist s hs j)

theorem squareTwoJunctionsOpposite : SquareTwoJunctionsOpposite := by
  intro D I J hj
  classical
  obtain ⟨x,y,hxy,hJ⟩ := Finset.card_eq_two.mp hj
  have hset : (↑(J.junctions .target) : Set Plane) = {x,y} := by
    rw [hJ]
    simp
  have H (j : Fin 4) :
      halfRegion equalAreaSide j x ∨ halfRegion equalAreaSide j y := by
    obtain ⟨p,hp,hr⟩ := halfPath_has_junction D j
    have hm := (J.junctionExact .target p).mpr hp
    rw [hJ] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact Or.inl hr
    · exact Or.inr hr
  obtain ⟨hx,hy,hopp⟩ := two_points_hit_halves x y H
  exact ⟨x,y,hxy,hset,hx,hy,hopp⟩

#print axioms squareTwoJunctionsOpposite

end CurvedDudeney.Eta
