import CurvedDudeney.Beta

set_option autoImplicit false
noncomputable section

namespace CurvedDudeney.Gamma
open Set

def Circularity : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I)
    (R : SimpleRay F) (G : RecurrentCore R), G.graph.Circular

def Terminal : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I)
    (R : SimpleRay F) (G : RecurrentCore R), G.graph.Circular → False

/-- R2 §5(a): a compact set admits no strict isometric self-inclusion.
The argument uses only metric compactness, not rectifiability. -/
theorem compact_image_eq_of_subset {X : Type*} [MetricSpace X]
    (K : Set X) (hK : IsCompact K) (f : X → X) (hf : Isometry f)
    (hsub : f '' K ⊆ K) : f '' K = K := by
  classical
  apply Subset.antisymm hsub
  intro x hx
  by_contra hn
  have hopen : IsOpen (f '' K)ᶜ := (hK.image hf.continuous).isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hn
  let u : ℕ → X := Nat.rec x (fun _ y => f y)
  have hu : ∀ n, u n ∈ K := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      exact hsub ⟨u n, ih, rfl⟩
  have hsep : ∀ i j : ℕ, i < j → δ ≤ dist (u i) (u j) := by
    intro i
    induction i with
    | zero =>
      intro j hij
      cases j with
      | zero => omega
      | succ j =>
        by_contra! hlt
        have hm : u (j+1) ∈ Metric.ball x δ := by
          apply Metric.mem_ball.mpr
          rw [dist_comm]
          exact hlt
        exact (hball hm) ⟨u j, hu j, rfl⟩
    | succ i ih =>
      intro j hij
      cases j with
      | zero => omega
      | succ j =>
        change δ ≤ dist (f (u i)) (f (u j))
        rw [hf.dist_eq]
        exact ih j (by omega)
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded
    (δ / 2) (by positivity)
  have hnear : ∀ n : ℕ, ∃ y ∈ t, dist (u n) y < δ / 2 := by
    intro n
    have hm := hcov (hu n)
    simpa only [Set.mem_iUnion, Metric.mem_ball] using hm
  choose c hc hd using hnear
  letI : Finite t := ht
  obtain ⟨i, j, hij, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨c n, hc n⟩ : t))
  have hcij : c i = c j := congrArg Subtype.val heq
  have hdij : dist (u i) (u j) < δ := by
    have htri := dist_triangle (u i) (c i) (u j)
    have hdi := hd i
    have hdj := hd j
    rw [← hcij, dist_comm (u j)] at hdj
    linarith
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (not_lt_of_ge (hsep i j hlt)) hdij
  · exact (not_lt_of_ge (hsep j i hgt)) (by simpa only [dist_comm] using hdij)

/-- R2 §5: two degree-three vertices of a connected reduced multigraph.
The input counts loops twice in the degree, and bridges once. -/
theorem reduced_two_vertex_counts (l r k : ℕ)
    (hl : 2*l+k=3) (hr : 2*r+k=3) (hk : 0 < k) :
    (l=0 ∧ r=0 ∧ k=3) ∨ (l=1 ∧ r=1 ∧ k=1) := by
  omega

/-- A single degree-four vertex in the reduced graph has two loops. -/
theorem reduced_one_vertex_count (l : ℕ) (h : 2*l=4) : l=2 := by
  omega

/-- Degree excess after suppression: a list of strictly branching degrees
with total excess two consists of one degree four or two degrees three. -/
theorem branching_degree_list (ds : List ℕ)
    (hmin : ∀ d ∈ ds, 3 ≤ d) (hsum : (ds.map (fun d => d-2)).sum = 2) :
    ds = [4] ∨ ds = [3,3] := by
  cases ds with
  | nil => simp at hsum
  | cons d ds =>
    have hd : 3 ≤ d := hmin d (by simp)
    cases ds with
    | nil =>
      simp at hsum
      left
      congr 1
      omega
    | cons e es =>
      have he : 3 ≤ e := hmin e (by simp)
      cases es with
      | nil =>
        simp at hsum
        have hd' : d = 3 := by omega
        have he' : e = 3 := by omega
        simp [hd', he']
      | cons f fs =>
        have hf : 3 ≤ f := hmin f (by simp)
        simp only [List.map_cons, List.sum_cons] at hsum
        omega

/-- Rotational affine maps which agree after the two possible
compositions at one point commute everywhere. No determinant premise
is hidden here: the rotation-shaped coordinate expressions are inputs. -/
theorem rotation_coordinates_commute (A B : Plane → Plane)
    (a b c d ax ay bx by₀ : ℝ) (p : Plane)
    (ha : ∀ x, A x 0 = a*x 0-b*x 1+ax ∧ A x 1 = b*x 0+a*x 1+ay)
    (hb : ∀ x, B x 0 = c*x 0-d*x 1+bx ∧ B x 1 = d*x 0+c*x 1+by₀)
    (hp : A (B p) = B (A p)) :
    Function.Commute A B := by
  intro x
  have h0 := congrArg (fun z : Plane => z 0) hp
  have h1 := congrArg (fun z : Plane => z 1) hp
  have e0 : A (B x) 0 - B (A x) 0 = A (B p) 0 - B (A p) 0 := by
    rw [(ha (B x)).1, (hb (A x)).1, (ha (B p)).1, (hb (A p)).1,
      (ha x).1, (ha x).2, (hb x).1, (hb x).2,
      (ha p).1, (ha p).2, (hb p).1, (hb p).2]
    ring
  have e1 : A (B x) 1 - B (A x) 1 = A (B p) 1 - B (A p) 1 := by
    rw [(ha (B x)).2, (hb (A x)).2, (ha (B p)).2, (hb (A p)).2,
      (ha x).1, (ha x).2, (hb x).1, (hb x).2,
      (ha p).1, (ha p).2, (hb p).1, (hb p).2]
    ring
  ext i
  fin_cases i
  · exact sub_eq_zero.mp (e0.trans (sub_eq_zero.mpr h0))
  · exact sub_eq_zero.mp (e1.trans (sub_eq_zero.mpr h1))

/-- The endpoint identities of the increasing, swapped exchange imply
agreement at the domain cut. -/
theorem exchange_commute_at_cut (A B : Plane → Plane) (s p q t : Plane)
    (hA0 : A s = q) (hAp : A p = t)
    (hBp : B p = s) (hBt : B t = q) :
    A (B p) = B (A p) := by
  rw [hBp, hA0, hAp, hBt]

/-- A commuting map preserves a uniquely determined fixed point. -/
theorem commuting_preserves_unique_fixed {X : Type*} (A B : X → X)
    (h : Function.Commute A B) (o : X) (ho : A o = o)
    (unique : ∀ x, A x = x → x = o) : B o = o := by
  apply unique
  rw [h o, ho]

/-- R2 §5: the actual exchange orbit is on a single positive-radius
sphere as soon as its two branch maps have a common fixed point. -/
theorem exchange_circular_of_fixed (E : Exchange) (o : Plane)
    (hfix : ∀ b, E.branchMap b o = o) : E.whole.IsCircular := by
  have hdist : ∀ n, dist (E.orbit n) o = dist (E.orbit 0) o := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨b, _, hb⟩ := E.step n
      calc
        dist (E.orbit (n+1)) o = dist (E.branchMap b (E.orbit n))
            (E.branchMap b o) := by rw [hb, hfix b]
        _ = dist (E.orbit n) o := (E.branchMap b).dist_eq _ _
        _ = dist (E.orbit 0) o := ih
  have hr : 0 < dist (E.orbit 0) o := by
    by_contra! hn
    have hz : dist (E.orbit 0) o = 0 := le_antisymm hn dist_nonneg
    have h0 : E.orbit 0 = o := dist_eq_zero.mp hz
    have h1 : E.orbit 1 = o := dist_eq_zero.mp ((hdist 1).trans hz)
    exact (by decide : (0 : ℕ) ≠ 1) (E.simple (h0.trans h1.symm))
  refine ⟨o, dist (E.orbit 0) o, hr, ?_⟩
  have hdense : closure (Set.range E.orbit) = E.whole.carrier := by
    simpa using E.denseTails 0
  rw [← hdense]
  apply closure_minimal _ Metric.isClosed_sphere
  rintro _ ⟨n, rfl⟩
  exact Metric.mem_sphere.mpr (hdist n)

/-- Circularity propagates across an actual transport with a whole
attachment at the destination. Owners and attachment sets are those
of the original material graph. -/
theorem circular_forward {D : Three} (G : MaterialGraph D)
    (e : Fin G.edgeCount)
    (hwhole : (G.attachment e true).carrier = (G.arc (G.endpoint e true)).arc.carrier)
    (hc : (G.arc (G.endpoint e false)).arc.IsCircular) :
    (G.arc (G.endpoint e true)).arc.IsCircular := by
  obtain ⟨o, r, hr, hs⟩ := hc
  refine ⟨G.transport e o, r, hr, ?_⟩
  intro p hp
  rw [← hwhole, ← G.wholeMatch e] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hq' := hs (G.attachmentContained e false hq)
  rw [Metric.mem_sphere, (G.transport e).dist_eq]
  exact Metric.mem_sphere.mp hq'

theorem circular_backward {D : Three} (G : MaterialGraph D)
    (e : Fin G.edgeCount)
    (hwhole : (G.attachment e false).carrier = (G.arc (G.endpoint e false)).arc.carrier)
    (hc : (G.arc (G.endpoint e true)).arc.IsCircular) :
    (G.arc (G.endpoint e false)).arc.IsCircular := by
  obtain ⟨o, r, hr, hs⟩ := hc
  refine ⟨(G.transport e).symm o, r, hr, ?_⟩
  intro p hp
  have hq : G.transport e p ∈ (G.attachment e true).carrier := by
    rw [← G.wholeMatch e, hwhole]
    exact ⟨p, hp, rfl⟩
  have hq' := Metric.mem_sphere.mp (hs (G.attachmentContained e true hq))
  apply Metric.mem_sphere.mpr
  calc
    dist p ((G.transport e).symm o) =
        dist (G.transport e p) (G.transport e ((G.transport e).symm o)) :=
      ((G.transport e).dist_eq _ _).symm
    _ = r := by simpa using hq'

/-- Directed traversal of a graph edge whose destination attachment
is the entire material arc. -/
def WholeStep {D : Three} (G : MaterialGraph D)
    (v w : Fin G.vertexCount) : Prop :=
  (∃ e, G.endpoint e false = v ∧ G.endpoint e true = w ∧
    (G.attachment e true).carrier = (G.arc w).arc.carrier) ∨
  (∃ e, G.endpoint e true = v ∧ G.endpoint e false = w ∧
    (G.attachment e false).carrier = (G.arc w).arc.carrier)

theorem circular_step {D : Three} (G : MaterialGraph D)
    {v w : Fin G.vertexCount} (h : WholeStep G v w)
    (hc : (G.arc v).arc.IsCircular) : (G.arc w).arc.IsCircular := by
  rcases h with ⟨e, hv, hw, hh⟩ | ⟨e, hv, hw, hh⟩
  · rw [← hv] at hc
    rw [← hw] at hh ⊢
    exact circular_forward G e hh hc
  · rw [← hv] at hc
    rw [← hw] at hh ⊢
    exact circular_backward G e hh hc

theorem circular_reachable {D : Three} (G : MaterialGraph D)
    {v w : Fin G.vertexCount} (h : Relation.ReflTransGen (WholeStep G) v w)
    (hc : (G.arc v).arc.IsCircular) : (G.arc w).arc.IsCircular := by
  induction h with
  | refl => exact hc
  | tail _ hstep ih => exact circular_step G hstep ih

/-- Proposed γ-local return interface, indexed by the very same ray
and material core. Constructing it, including the actual return words
and their orientation, remains a separate proof obligation. -/
structure RootReturn {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (G : RecurrentCore R) where
  root : Fin G.graph.vertexCount
  exchange : Exchange
  wholeEq : exchange.whole = (G.graph.arc root).arc
  time : ℕ → ℕ
  strictTime : StrictMono time
  actualOwner : ∀ n, (R.visit (time n)).atPoint.owner = (G.graph.arc root).owner
  actualPoint : ∀ n, (R.visit (time n)).atPoint.point = exchange.orbit n
  reaches : ∀ v, Relation.ReflTransGen (WholeStep G.graph) root v

theorem circular_of_root_fixed {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (G : RecurrentCore R) (W : RootReturn G)
    (o : Plane) (hfix : ∀ b, W.exchange.branchMap b o = o) :
    G.graph.Circular := by
  intro v
  apply circular_reachable G.graph (W.reaches v)
  rw [← W.wholeEq]
  exact exchange_circular_of_fixed W.exchange o hfix

/-- R2 §7: divisibility of the two corner counts in an angle component.
Angles are measured in units of π/6 for this integer consequence only. -/
theorem corner_component_congruence (m n k : ℤ)
    (h : 2*m-3*n=6*k) : m % 3 = 0 ∧ n % 2 = 0 := by
  omega

/-- R2 §7: leaf count identity with degrees 1, 2 and 3. -/
theorem leaf_count (l d2 d3 e v b : ℤ)
    (hv : v=l+d2+d3) (hd : 2*e=l+2*d2+3*d3)
    (hb : b=e-v+1) : l=2-2*b+d3 := by
  omega

/-- R2 §7: strict intersection parameters for inward normals from
two different triangle sides. The actual seam containment and local
noncrossing adapter are separate geometric obligations. -/
theorem perpendicular_parameters (h a x t : ℝ)
    (hh : 0 < h) (hsq : h*h=3) (ha : 2/h < a)
    (hxlo : a/h ≤ x) (hxhi : x ≤ 2-a/h)
    (htlo : a/h ≤ t) (hthi : t ≤ 2-a/h) :
    0 < (2*t-x)/h ∧ (2*t-x)/h < a ∧
    0 < (2*x-t)/h ∧ (2*x-t)/h < a := by
  have hmul : (a/h)*h = a := div_mul_cancel₀ a (ne_of_gt hh)
  have hq : 3*(a/h) = a*h := by
    calc
      3*(a/h) = (h*h)*(a/h) := by rw [hsq]
      _ = ((a/h)*h)*h := by ring
      _ = a*h := by rw [hmul]
  have hab : 2 < a*h := (div_lt_iff₀ hh).mp ha
  refine ⟨(lt_div_iff₀ hh).mpr ?_, (div_lt_iff₀ hh).mpr ?_,
    (lt_div_iff₀ hh).mpr ?_, (div_lt_iff₀ hh).mpr ?_⟩ <;> linarith

theorem infinite (ray : InfiniteRay) (rank : Beta.RankReduction)
    (circle : Circularity) (terminal : Terminal) : InfiniteCase := by
  intro D I F h
  obtain ⟨R⟩ := ray D I F h
  obtain ⟨G⟩ := rank D I F R
  exact terminal D I F R G (circle D I F R G)

end CurvedDudeney.Gamma
