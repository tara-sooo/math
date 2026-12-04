import CurvedDudeney.FiniteGeometry
import CurvedDudeney.Alpha.Transport

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open Set

abbrev ArcParameter := ↥(Set.Icc (0 : ℝ) 1)

def paramZero : ArcParameter := ⟨0, by constructor <;> norm_num⟩
def paramOne : ArcParameter := ⟨1, by constructor <;> norm_num⟩

/-- The first exit is the least parameter whose distance equals the
chosen radius. Its existence requires neither rectifiability nor tangents. -/
theorem firstExit_exists (a : Arc) (r : ℝ) (hr : 0 < r)
    (hend : r ≤ dist a.finish a.start) : Nonempty (FirstExit a r) := by
  let f : ArcParameter → ℝ := fun t => dist (a.point t) a.start
  have hf : Continuous f := a.continuous.dist continuous_const
  have hz : f paramZero = 0 := dist_self _
  have ho : f paramOne = dist a.finish a.start := rfl
  letI : CompactSpace ArcParameter := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : PreconnectedSpace ArcParameter := Subtype.preconnectedSpace isPreconnected_Icc
  let E : Set ArcParameter := {t | f t = r}
  have hEclosed : IsClosed E := isClosed_eq hf continuous_const
  have hEnonempty : E.Nonempty := by
    obtain ⟨t, ht⟩ := intermediate_value_univ₂ (a := paramZero) (b := paramOne)
      hf (continuous_const : Continuous (fun _ : ArcParameter => r))
      (by rw [hz]; exact hr.le) (by rw [ho]; exact hend)
    exact ⟨t,ht⟩
  obtain ⟨t, ht, hleast⟩ := hEclosed.isCompact.exists_isMinOn hEnonempty
    (continuous_subtype_val.continuousOn : ContinuousOn (fun u : ArcParameter => (u : ℝ)) E)
  refine ⟨⟨t, hr, ht, ?_⟩⟩
  intro u hu
  change f u < r
  by_contra h
  have hge : r ≤ f u := le_of_not_gt h
  let g : ℝ → ℝ := fun v => if hv : v ∈ Icc (0 : ℝ) 1 then f ⟨v,hv⟩ else 0
  have hg (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : g v = f ⟨v,hv⟩ := dif_pos hv
  have hgc : ContinuousOn g (Icc 0 1) := by
    rw [continuousOn_iff_continuous_restrict]
    have he : Set.restrict (Icc (0 : ℝ) 1) g = f := by
      funext v
      exact hg v v.property
    rw [he]
    exact hf
  have hgu : g u.val = f u := hg u.val u.property
  have hgz : g 0 = 0 := (hg 0 paramZero.property).trans hz
  have hsub : Icc (0 : ℝ) u.val ⊆ Icc 0 1 := fun v hv =>
    ⟨hv.1, hv.2.trans u.property.2⟩
  have hmem : r ∈ Icc (g 0) (g u.val) := by
    rw [hgz,hgu]
    exact ⟨hr.le,hge⟩
  obtain ⟨v,hv,hvr⟩ := intermediate_value_Icc u.property.1 (hgc.mono hsub) hmem
  let w : ArcParameter := ⟨v, hsub hv⟩
  have hw : w ∈ E := by
    change f w = r
    rw [← hg v (hsub hv)]
    exact hvr
  have hle : t.val ≤ w.val := hleast hw
  exact (not_le_of_gt hu) (show t.val ≤ u.val from hle.trans hv.2)

/-- Both the parameter and the point are uniquely determined by the
ordered actual arc. -/
theorem firstExit_parameter_unique {a : Arc} {r : ℝ} (E F : FirstExit a r) :
    E.parameter = F.parameter := by
  rcases lt_trichotomy E.parameter F.parameter with h | h | h
  · have hc := F.earlier E.parameter h
    rw [E.distance] at hc
    exact (lt_irrefl _ hc).elim
  · exact h
  · have hc := E.earlier F.parameter h
    rw [F.distance] at hc
    exact (lt_irrefl _ hc).elim

theorem firstExit_point_unique {a : Arc} {r : ℝ} (E F : FirstExit a r) :
    E.point = F.point := congrArg a.point (firstExit_parameter_unique E F)

/-- Actual parametrized rigid transport, including reflections. -/
def moveArc (a : Arc) (g : Plane ≃ᵢ Plane) : Arc where
  point := fun t => g (a.point t)
  continuous := g.continuous.comp a.continuous
  injective := g.injective.comp a.injective

def moveFirstExit {a : Arc} {r : ℝ} (E : FirstExit a r) (g : Plane ≃ᵢ Plane) :
    FirstExit (moveArc a g) r where
  parameter := E.parameter
  radius_pos := E.radius_pos
  distance := by
    change dist (g (a.point E.parameter)) (g a.start) = r
    rw [g.isometry.dist_eq, E.distance]
  earlier := by
    intro t ht
    change dist (g (a.point t)) (g a.start) < r
    rw [g.isometry.dist_eq]
    exact E.earlier t ht

theorem moveFirstExit_point {a : Arc} {r : ℝ} (E : FirstExit a r) (g : Plane ≃ᵢ Plane) :
    (moveFirstExit E g).point = g E.point := rfl

def reverseParam (t : ArcParameter) : ArcParameter :=
  ⟨1-t.val, by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem reverseParam_involutive : Function.Involutive reverseParam := by
  intro t
  apply Subtype.ext
  change 1-(1-t.val) = t.val
  ring

def reverseArc (a : Arc) : Arc where
  point := fun t => a.point (reverseParam t)
  continuous := a.continuous.comp (by
    apply Continuous.subtype_mk
    exact continuous_const.sub continuous_subtype_val)
  injective := a.injective.comp reverseParam_involutive.injective

theorem reverseArc_start (a : Arc) : (reverseArc a).start = a.finish := by
  change a.point (reverseParam paramZero) = a.point paramOne
  congr 1
  apply Subtype.ext
  norm_num [reverseParam,paramZero,paramOne]

theorem reverseArc_finish (a : Arc) : (reverseArc a).finish = a.start := by
  change a.point (reverseParam paramOne) = a.point paramZero
  congr 1
  apply Subtype.ext
  norm_num [reverseParam,paramZero,paramOne]

theorem reverseArc_carrier (a : Arc) : (reverseArc a).carrier = a.carrier := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨reverseParam t,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨reverseParam t, congrArg a.point (reverseParam_involutive t)⟩

/-- A continuous decreasing endpoint exchange has exactly one fixed
interval parameter. This supplies the splitting point once the stabilizer
has been identified with an order-reversing map of the actual arc. -/
theorem endpoint_exchange_fixed (g : ArcParameter → ArcParameter)
    (hg : Continuous g) (anti : StrictAnti g)
    (h0 : g paramZero = paramOne) (h1 : g paramOne = paramZero) :
    ∃! t, g t = t := by
  letI : PreconnectedSpace ArcParameter := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨t, ht⟩ := intermediate_value_univ₂ (a := paramOne) (b := paramZero)
    (continuous_subtype_val.comp hg) continuous_subtype_val
    (by change (g paramOne).val ≤ paramOne.val; rw [h1]; norm_num [paramZero,paramOne])
    (by change paramZero.val ≤ (g paramZero).val; rw [h0]; norm_num [paramZero,paramOne])
  have he : g t = t := Subtype.ext ht
  refine ⟨t,he,?_⟩
  intro u hu
  rcases lt_trichotomy u t with h | h | h
  · have ht' := anti h
    rw [he,hu] at ht'
    exact (lt_asymm h ht').elim
  · exact h
  · have ht' := anti h
    rw [he,hu] at ht'
    exact (lt_asymm h ht').elim

/-- First exits chosen with disjoint endpoint balls are distinct. -/
theorem opposite_exits_distinct (a : Arc) (r : ℝ)
    (h : 2*r < dist a.start a.finish)
    (X : FirstExit a r) (Y : FirstExit (reverseArc a) r) :
    X.point ≠ Y.point := by
  intro he
  have hx : dist X.point a.start = r := X.distance
  have hy : dist Y.point a.finish = r := by
    rw [← reverseArc_start a]
    exact Y.distance
  have ht := dist_triangle a.start X.point a.finish
  rw [dist_comm a.start X.point, hx, he,hy] at ht
  linarith

/-- Evaluate a nonvertical affine carrier at first coordinate u. -/
def lineHeight (a b : Plane) (u : ℝ) : ℝ :=
  a 1 + (b 1-a 1)*(u-a 0)/(b 0-a 0)

theorem avoid_line_above (a b : Plane) (u v : ℝ)
    (hne : a ≠ b) (hu : a 0 < u) (hv : lineHeight a b u < v) :
    NoncollinearTurn a b (WithLp.toLp 2 ![u,v]) := by
  change (b 0-a 0)*(v-b 1)-(b 1-a 1)*(u-b 0) ≠ 0
  intro h
  by_cases he : b 0 = a 0
  · have hd : b 1 ≠ a 1 := by
      intro h1
      apply hne
      ext i
      fin_cases i
      · exact he.symm
      · exact h1.symm
    rw [he,sub_self,zero_mul,zero_sub,neg_eq_zero] at h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact hd (sub_eq_zero.mp h1)
    · linarith
  · have hprod : (v-a 1)*(b 0-a 0) = (b 1-a 1)*(u-a 0) := by
      nlinarith only [h]
    have hd : b 0-a 0 ≠ 0 := sub_ne_zero.mpr he
    have hh : v-a 1 = (b 1-a 1)*(u-a 0)/(b 0-a 0) :=
      (eq_div_iff hd).2 hprod
    unfold lineHeight at hv
    linarith

/-- The middle artificial point can be chosen off all three carrier
lines. No containment or embedding property is imposed. -/
theorem four_path_middle (v x y w : Plane) (hvx : v ≠ x) (hxy : x ≠ y) (hyw : y ≠ w) :
    ∃ z : Plane, NoncollinearTurn v x z ∧ NoncollinearTurn x z y ∧
      NoncollinearTurn z y w := by
  let u := max (max (v 0) (x 0)) (y 0) + 1
  let s := max (max (lineHeight v x u) (lineHeight x y u)) (lineHeight y w u) + 1
  let z : Plane := WithLp.toLp 2 ![u,s]
  have hu1 : v 0 < u := by dsimp [u]; linarith [le_max_left (v 0) (x 0), le_max_left (max (v 0) (x 0)) (y 0)]
  have hu2 : x 0 < u := by dsimp [u]; linarith [le_max_right (v 0) (x 0), le_max_left (max (v 0) (x 0)) (y 0)]
  have hu3 : y 0 < u := by dsimp [u]; linarith [le_max_right (max (v 0) (x 0)) (y 0)]
  have hs1 : lineHeight v x u < s := by dsimp only [s]; linarith [le_max_left (lineHeight v x u) (lineHeight x y u), le_max_left (max (lineHeight v x u) (lineHeight x y u)) (lineHeight y w u)]
  have hs2 : lineHeight x y u < s := by dsimp only [s]; linarith [le_max_right (lineHeight v x u) (lineHeight x y u), le_max_left (max (lineHeight v x u) (lineHeight x y u)) (lineHeight y w u)]
  have hs3 : lineHeight y w u < s := by dsimp only [s]; linarith [le_max_right (max (lineHeight v x u) (lineHeight x y u)) (lineHeight y w u)]
  have h1 : NoncollinearTurn v x z := avoid_line_above v x u s hvx hu1 hs1
  have h2 : NoncollinearTurn x y z := avoid_line_above x y u s hxy hu2 hs2
  have h3 : NoncollinearTurn y w z := avoid_line_above y w u s hyw hu3 hs3
  refine ⟨z,h1,?_,?_⟩
  · unfold NoncollinearTurn at h2 ⊢
    intro h
    apply h2
    nlinarith only [h]
  · unfold NoncollinearTurn at h3 ⊢
    intro h
    apply h3
    nlinarith only [h]

/-- A concrete formal four-edge path for one actual nonlinear arc.
This does not assert that the formal drawing is simple. -/
structure FormalFourPath (a : Arc) (r : ℝ) where
  startExit : FirstExit a r
  finishExit : FirstExit (reverseArc a) r
  middle : Plane
  turn1 : NoncollinearTurn a.start startExit.point middle
  turn2 : NoncollinearTurn startExit.point middle finishExit.point
  turn3 : NoncollinearTurn middle finishExit.point a.finish

theorem formalFourPath_exists (a : Arc) (r : ℝ) (hr : 0 < r)
    (hd : 2*r < dist a.start a.finish) : Nonempty (FormalFourPath a r) := by
  have he : r ≤ dist a.finish a.start := by rw [dist_comm]; linarith
  obtain ⟨X⟩ := firstExit_exists a r hr he
  obtain ⟨Y⟩ := firstExit_exists (reverseArc a) r hr (by
    rw [reverseArc_start,reverseArc_finish]
    linarith)
  have hx : a.start ≠ X.point := by
    intro h
    have hx' := X.distance
    change dist X.point a.start = r at hx'
    rw [h,dist_self] at hx'
    linarith
  have hy : Y.point ≠ a.finish := by
    intro h
    have hy' := Y.distance
    change dist Y.point (reverseArc a).start = r at hy'
    rw [reverseArc_start,h,dist_self] at hy'
    linarith
  obtain ⟨z,h1,h2,h3⟩ := four_path_middle a.start X.point Y.point a.finish hx
    (opposite_exits_distinct a r hd X Y) hy
  exact ⟨⟨X,Y,z,h1,h2,h3⟩⟩

/-- A common strictly positive radius for a finite set of constraints. -/
theorem finite_uniform_radius {X : Type} (s : Finset X) (d : X → ℝ)
    (hd : ∀ x ∈ s, 0 < d x) : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ s, r < d x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a t ha ih =>
    have hda := hd a (Finset.mem_insert_self a t)
    obtain ⟨r,hr,hrd⟩ := ih (fun x hx => hd x (Finset.mem_insert_of_mem hx))
    refine ⟨min r (d a/2), lt_min hr (by linarith), ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_left _ _) (hrd x hx)

/-- A single common radius gives first exits and a noncollinear
four-edge path on every arc in a finite family. Matching-class
synchronization still has to be constructed from actual rigid maps. -/
theorem common_four_paths (n : ℕ) (arc : Fin n → Arc) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, Nonempty (FormalFourPath (arc i) r) := by
  let d := fun i : Fin n => dist (arc i).start (arc i).finish / 2
  obtain ⟨r,hr,h⟩ := finite_uniform_radius Finset.univ d (by
    intro i _
    exact div_pos (dist_pos.mpr (Alpha.arc_start_ne_finish (arc i))) (by norm_num))
  refine ⟨r,hr,?_⟩
  intro i
  apply formalFourPath_exists (arc i) r hr
  have hi := h i (Finset.mem_univ i)
  dsimp [d] at hi
  linarith

/-- Exact finite boundary cutpoints: original residual saturation and
the endpoints of all selected carriers. -/
def finiteCutpoints {D : Three} {I : Incidence D} (F : Skeleton I) (i : Fin 3) : Set Plane :=
  {x | ∃ p : IntrinsicPoint D, p ∈ F.residual ∧ p.owner = i ∧ x = p.point} ∪
  {x | ∃ a ∈ F.selected, a.owner = i ∧ (x = a.arc.start ∨ x = a.arc.finish)}

theorem finiteCutpoints_finite {D : Three} {I : Incidence D} (F : Skeleton I)
    (h : FiniteResidual F) (i : Fin 3) : (finiteCutpoints F i).Finite := by
  classical
  unfold finiteCutpoints
  apply Set.Finite.union
  · apply (h.image IntrinsicPoint.point).subset
    rintro x ⟨p,hp,_,rfl⟩
    exact ⟨p,hp,rfl⟩
  · have h1 : ((↑(F.selected.map (fun a => a.arc.start)).toFinset : Set Plane)).Finite :=
      Finset.finite_toSet _
    have h2 : ((↑(F.selected.map (fun a => a.arc.finish)).toFinset : Set Plane)).Finite :=
      Finset.finite_toSet _
    apply (h1.union h2).subset
    rintro x ⟨a,ha,_,hx⟩
    rcases hx with rfl | rfl
    · left
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
    · right
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)

end CurvedDudeney.Delta
