import CurvedJ3.ExteriorReturn

/-! # One-step atlas derived from genuinely local Euclidean distance data

One does not need to prescribe disjoint chart domains, a global orientation,
or an extension isometry at each ordinary point. They are recovered from
pairwise distance preservation on a single neighborhood and its next-step
terminal/ordinary alternative. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Return
open Set Function
open scoped Classical

private theorem real_two_centers {a b u v : ℝ} (hab : a ≠ b)
    (ha : dist u a = dist v a) (hb : dist u b = dist v b) : u = v := by
  simp only [Real.dist_eq, abs_eq_abs] at ha hb
  rcases ha with h | h
  · linarith
  rcases hb with h' | h'
  · linarith
  · exfalso; apply hab; linarith

private theorem open_two_points {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U) :
    ∃ y ∈ U, x ≠ y := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨x+r/2,hs ?_,?_⟩
  · rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  · linarith

def real_translate (c : ℝ) : ℝ ≃ᵢ ℝ where
  toFun := fun t => t+c
  invFun := fun t => t-c
  left_inv := fun t => by ring
  right_inv := fun t => by ring
  isometry_toFun := isometry_iff_dist_eq.mpr fun u v => by
    simp only [Real.dist_eq,add_sub_add_right_eq_sub]

def real_reflect (c : ℝ) : ℝ ≃ᵢ ℝ where
  toFun := fun t => c-t
  invFun := fun t => c-t
  left_inv := fun t => by ring
  right_inv := fun t => by ring
  isometry_toFun := isometry_iff_dist_eq.mpr fun u v => by
    rw [Real.dist_eq,Real.dist_eq,show c-u-(c-v) = -(u-v) by ring,abs_neg]

/-- Distance preservation on any neighborhood implies agreement there with
one of the two global types of line isometry, without a surjectivity
assumption on the original function. -/
theorem local_distance_extension {F : ℝ → ℝ} {U : Set ℝ} {x : ℝ} (hU : IsOpen U)
    (hx : x ∈ U) (d : ∀ s ∈ U, ∀ t ∈ U, dist (F s) (F t) = dist s t) :
    ∃ g : ℝ ≃ᵢ ℝ, EqOn F g U := by
  obtain ⟨y,hy,hxy⟩ := open_two_points hU hx
  have h : |F y - F x| = |y-x| := d y hy x hx
  have agree (g : ℝ ≃ᵢ ℝ) (hxg : F x = g x) (hyg : F y = g y) : EqOn F g U := by
    intro t ht
    apply real_two_centers (g.injective.ne hxy)
    · rw [← hxg,d t ht x hx,hxg,g.dist_eq]
    · rw [← hyg,d t ht y hy,hyg,g.dist_eq]
  rcases abs_eq_abs.mp h with hs | hs
  · let g := real_translate (F x-x)
    refine ⟨g,agree g ?_ ?_⟩
    · change F x = x+(F x-x); ring
    · change F y = y+(F x-x); linarith
  · let g := real_reflect (F x+x)
    refine ⟨g,agree g ?_ ?_⟩
    · change F x = F x+x-x; ring
    · change F y = F x+x-y; linarith

private theorem eq_isometries_on_open {g h : ℝ ≃ᵢ ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hU' : U.Nonempty) (eq : EqOn g h U) : g = h := by
  obtain ⟨x,hx⟩ := hU'
  obtain ⟨y,hy,hxy⟩ := open_two_points hU hx
  apply IsometryEquiv.ext
  intro z
  apply real_two_centers (h.injective.ne hxy)
  · rw [← eq hx,g.dist_eq,eq hx,h.dist_eq]
  · rw [← eq hy,g.dist_eq,eq hy,h.dist_eq]

/-- Relative to actual one-dimensional coordinates, these are strictly
one-step local hypotheses. The regular end result is not in the input. -/
def LocalDistance (F : ℝ → ℝ) (S E B : Set ℝ) : Prop :=
  ∀ x ∈ S, F x ∉ B → ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
    (∀ s ∈ U, ∀ t ∈ U, dist (F s) (F t) = dist s t) ∧
    ((∀ z ∈ U, F z ∈ E) ∨ (∀ z ∈ U, F z ∉ E))

/-- All chart domains can be recovered canonically by grouping local
isometries by their global line extension and terminal bit. Thus artificial
subdivision points do not create spurious singularities. -/
def atlasOfLocalDistance {F : ℝ → ℝ} {S E B : Set ℝ} (L : LocalDistance F S E B) :
    Atlas F S E B ((ℝ ≃ᵢ ℝ) × Bool) := by
  let K := (ℝ ≃ᵢ ℝ) × Bool
  let raw (k : K) := {z : ℝ | F z = k.1 z ∧ (F z ∈ E ↔ k.2 = true)}
  let D (k : K) := interior (raw k)
  have inside (k : K) {z : ℝ} (hz : z ∈ D k) :
      F z = k.1 z ∧ (F z ∈ E ↔ k.2 = true) := (show z ∈ raw k from interior_subset hz)
  refine {
    dom := D
    isOpen_dom := fun _ => isOpen_interior
    disj := ?_
    covers := ?_
    isom := Prod.fst
    step := fun k _ hz => (inside k hz).1
    kind := ?_ }
  · intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    have heq : i.1 = j.1 := eq_isometries_on_open (isOpen_interior.inter isOpen_interior)
      (show (D i ∩ D j).Nonempty from ⟨x,hx,hy⟩)
      (fun _ hz => (inside i hz.1).1.symm.trans (inside j hz.2).1)
    have hb := (inside i hx).2.symm.trans (inside j hy).2
    have hb' : i.2 = j.2 := by
      cases h1 : i.2 <;> cases h2 : j.2 <;> simp_all
    exact hij (Prod.ext heq hb')
  · intro x hx hn
    obtain ⟨U,hU,hxU,hd,hkind⟩ := L x hx hn
    obtain ⟨g,hg⟩ := local_distance_extension hU hxU hd
    rcases hkind with hor | hor
    · refine ⟨(g,true),hU.subset_interior_iff.mpr ?_ hxU⟩
      exact fun z hz => ⟨hg hz,iff_of_true (hor z hz) rfl⟩
    · refine ⟨(g,false),hU.subset_interior_iff.mpr ?_ hxU⟩
      exact fun z hz => ⟨hg hz,iff_of_false (hor z hz) (show false ≠ true by decide)⟩
  · intro k
    cases h : k.2 with
    | true => exact Or.inl fun _ hz => (inside k hz).2.mpr h
    | false => exact Or.inr fun _ hz hh => by have := (inside k hz).2.mp hh; simp_all

#print axioms local_distance_extension
#print axioms atlasOfLocalDistance
end RegularPolygonJordan.Return
