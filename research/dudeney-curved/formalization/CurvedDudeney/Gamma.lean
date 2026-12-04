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
    simp only [Set.mem_iUnion, Metric.mem_ball] at hm
    obtain ⟨y, hy, hdy⟩ := hm
    exact ⟨y, hy, hdy⟩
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
    (hl : 2*l+k=3) (hr : 2*r+k=3) (_hk : 0 < k) :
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

/-- R2 §5(b): nested congruent compact sets coincide. -/
theorem nested_congruent_eq {X : Type*} [MetricSpace X]
    (P Q : Set X) (hQ : IsCompact Q) (f : X → X) (hf : Isometry f)
    (himage : f '' Q = P) (hsub : P ⊆ Q) : P = Q := by
  rw [← himage]
  apply compact_image_eq_of_subset Q hQ f hf
  rw [himage]
  exact hsub

/-- Two distinct isometric bisections of a compact ordered arc cannot
have nested prefixes P ⊊ Q and reverse-nested suffixes T ⊆ S.
The order and prefix/suffix identities are supplied by the actual arc
parametrization; no length functional is involved. -/
theorem nested_bisection_eq {X : Type*} [MetricSpace X]
    (P Q S T : Set X) (hQ : IsCompact Q)
    (A B : X → X) (hA : Isometry A) (hB : Isometry B)
    (hPQ : P ⊆ Q) (hTS : T ⊆ S)
    (hAT : A '' Q = T) (hBP : B '' S = P) : P = Q := by
  have hs : (B ∘ A) '' Q ⊆ P := by
    rw [← Set.image_image, hAT, ← hBP]
    exact Set.image_mono hTS
  have he := compact_image_eq_of_subset Q hQ (B ∘ A) (hB.comp hA)
    (hs.trans hPQ)
  rw [he] at hs
  exact Subset.antisymm hPQ hs

/-- R2 §5: unique fixed point of a nontranslation rotation-shaped
affine map in actual Euclidean coordinates. -/
theorem rotation_coordinates_unique_fixed (A : Plane → Plane)
    (a b tx ty : ℝ) (hn : (1-a)^2+b^2 ≠ 0)
    (hA : ∀ x, A x 0 = a*x 0-b*x 1+tx ∧ A x 1 = b*x 0+a*x 1+ty) :
    ∃ o : Plane, A o = o ∧ ∀ x, A x = x → x = o := by
  let k := (1-a)^2+b^2
  have hk : k ≠ 0 := hn
  let x := ((1-a)*tx-b*ty)/k
  let y := (b*tx+(1-a)*ty)/k
  let o : Plane := WithLp.toLp 2 ![x,y]
  have h0 : o 0 = x := rfl
  have h1 : o 1 = y := rfl
  have hx : (1-a)*x+b*y=tx := by
    dsimp only [x,y]
    field_simp [hk] <;> dsimp only [k] <;> ring
  have hy : -b*x+(1-a)*y=ty := by
    dsimp only [x,y]
    field_simp [hk] <;> dsimp only [k] <;> ring
  refine ⟨o, ?_, ?_⟩
  · ext i
    fin_cases i
    · change A o 0 = o 0
      rw [(hA o).1,h0,h1]
      linarith
    · change A o 1 = o 1
      rw [(hA o).2,h0,h1]
      linarith
  · intro z hz
    have hz0 := congrArg (fun w : Plane => w 0) hz
    have hz1 := congrArg (fun w : Plane => w 1) hz
    change A z 0 = z 0 at hz0
    change A z 1 = z 1 at hz1
    rw [(hA z).1] at hz0
    rw [(hA z).2] at hz1
    have ex : (1-a)*(z 0-x)+b*(z 1-y)=0 := by
      nlinarith only [hz0,hx]
    have ey : -b*(z 0-x)+(1-a)*(z 1-y)=0 := by
      nlinarith only [hz1,hy]
    have px : k*(z 0-x)=0 := by
      calc
        k*(z 0-x) = (1-a)*((1-a)*(z 0-x)+b*(z 1-y)) -
            b*(-b*(z 0-x)+(1-a)*(z 1-y)) := by dsimp only [k]; ring
        _ = 0 := by rw [ex,ey]; ring
    have py : k*(z 1-y)=0 := by
      calc
        k*(z 1-y) = b*((1-a)*(z 0-x)+b*(z 1-y)) +
            (1-a)*(-b*(z 0-x)+(1-a)*(z 1-y)) := by dsimp only [k]; ring
        _ = 0 := by rw [ex,ey]; ring
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp ((mul_eq_zero.mp px).resolve_left hk)).trans h0.symm
    · exact (sub_eq_zero.mp ((mul_eq_zero.mp py).resolve_left hk)).trans h1.symm

/-- The terminal angle component containing the three triangle corners
has rank zero and exactly three leaves and one trivalent vertex. -/
theorem triangle_component_tree_counts (l d3 b : ℤ)
    (_hleaf : 3 ≤ l) (_htri : d3 ≤ 1) (_hcycle : 0 ≤ b)
    (_h : l = 2-2*b+d3) :
    l=3 ∧ d3=1 ∧ b=0 := by
  omega

/-- Equality case of the cone/diameter inequality in R2 §7. -/
theorem triangle_cone_diameter_equality (r t d : ℝ)
    (_hd : 0 < d) (hr : 0 < r) (hrt : r ≤ d)
    (ht : 0 < t) (htt : t ≤ d)
    (h : d*d ≤ r*r+t*t-r*t) : r=d ∧ t=d := by
  have hgap := mul_nonneg (sub_nonneg.mpr hrt) (sub_nonneg.mpr htt)
  constructor
  · by_contra hne
    have hstrict := mul_pos hr (sub_pos.mpr (lt_of_le_of_ne hrt hne))
    have hweak := mul_nonneg ht.le (sub_nonneg.mpr htt)
    nlinarith only [h,hgap,hstrict,hweak]
  · by_contra hne
    have hstrict := mul_pos ht (sub_pos.mpr (lt_of_le_of_ne htt hne))
    have hweak := mul_nonneg hr.le (sub_nonneg.mpr hrt)
    nlinarith only [h,hgap,hstrict,hweak]

/-- Interior of one regular closed piece misses the other whole piece. -/
theorem interior_disjoint_of_regular_closed {P Q : Set Plane}
    (hQ : closure (interior Q) = Q)
    (h : Disjoint (interior P) (interior Q)) : Disjoint (interior P) Q := by
  have hs : interior Q ⊆ (interior P)ᶜ := by
    intro x hx
    exact fun hp => (Set.disjoint_left.mp h) hp hx
  have hc := closure_minimal hs isOpen_interior.isClosed_compl
  rw [hQ] at hc
  exact Set.disjoint_left.mpr (fun _ hp hq => hc hq hp)

/-- The interior of the actual second cut never intersects the first
cut. This is a consequence of the original nested Split records, not
a planar graph realizability assumption. -/
theorem actual_two_cut_interiors_disjoint (topology : JordanPieceTopology)
    {P : Set Plane} {pieces : Fin 3 → Set Plane} (C : TwoCuts P pieces) :
    Disjoint C.first.cut.arc.carrier
      (C.second.cut.arc.carrier \ {C.second.cut.arc.start,C.second.cut.arc.finish}) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hm : x ∈ C.first.left ∩ C.first.right := by
    rw [C.first.meet]
    exact hx
  have hi := C.second.cut.inside hy
  cases h : C.splitLeft
  · have hr : x ∈ interior C.first.right := by simpa [h] using hi
    exact (Set.disjoint_left.mp (interior_disjoint_of_regular_closed
      (topology _ C.first.leftJordan).2.2.2.1 C.first.disjointInterior.symm)) hr hm.1
  · have hl : x ∈ interior C.first.left := by simpa [h] using hi
    exact (Set.disjoint_left.mp (interior_disjoint_of_regular_closed
      (topology _ C.first.rightJordan).2.2.2.1 C.first.disjointInterior)) hl hm.2

/-- Supporting lines of the two inward normals actually meet at the
parameters computed in perpendicular_parameters. -/
theorem perpendicular_coordinate_meeting (h x t : ℝ)
    (hh : 0 < h) (hsq : h*h=3) :
    x = t/2 + ((2*x-t)/h)*(h/2) ∧
    (2*t-x)/h = h*t/2 - ((2*x-t)/h)/2 := by
  constructor
  · field_simp [ne_of_gt hh] <;> ring
  · field_simp [ne_of_gt hh]
    nlinarith only [congrArg (fun z : ℝ => z*t) hsq]

theorem infinite (ray : InfiniteRay) (rank : Beta.RankReduction)
    (circle : Circularity) (terminal : Terminal) : InfiniteCase := by
  intro D I F h
  obtain ⟨R⟩ := ray D I F h
  obtain ⟨G⟩ := rank D I F R
  exact terminal D I F R G (circle D I F R G)

end CurvedDudeney.Gamma
