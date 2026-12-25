import Schoenflies.Graph.Redrawing

/-!
# Symmetric trims in round disks for actual compact arcs

A single radius works in a finite family. A trim uses the last visit
of the near disk and the first visit of the far disk, *both globally*.
A separation obtained from injectivity places these visits in prescribed
endpoint parameter windows. This makes the construction compatible with
interchanging the ends; simply using the first far visit after the last
near visit would not establish that property.
-/

noncomputable section
open Set Metric Schoenflies unitInterval
namespace CurvedJ3.PolyReplace

/-- Uniformly isolate the tips in prescribed endpoint windows of a finite
family of embedded arcs. All smaller positive radii work as well. -/
theorem common_round_radius {ι : Type*} [Finite ι] (f : ι → ℝ → Plane)
    (hc : ∀ i, ContinuousOn (f i) I) (hi : ∀ i, InjOn (f i) I)
    {L R : ℝ} (hL : 0 < L) (hR : R < 1) :
    ∃ ε > 0, ∀ r, 0 < r → r ≤ ε → ∀ i,
      Disjoint (closedBall (f i 0) r) (closedBall (f i 1) r) ∧
      (∀ t ∈ I, dist (f i t) (f i 0) ≤ r → t < L) ∧
      (∀ t ∈ I, dist (f i t) (f i 1) ≤ r → R < t) := by
  classical
  let P := fun (i : ι) (r : ℝ) =>
    Disjoint (closedBall (f i 0) r) (closedBall (f i 1) r) ∧
    (∀ t ∈ I, dist (f i t) (f i 0) ≤ r → t < L) ∧
    (∀ t ∈ I, dist (f i t) (f i 1) ≤ r → R < t)
  have down (i : ι) {r s : ℝ} (hrs : r ≤ s) (h : P i s) : P i r :=
    ⟨h.1.mono (closedBall_subset_closedBall hrs) (closedBall_subset_closedBall hrs),
     fun t ht hh => h.2.1 t ht (le_trans hh hrs),
     fun t ht hh => h.2.2 t ht (le_trans hh hrs)⟩
  have one (i : ι) : ∃ r > 0, P i r := by
    have hLeft : Icc L 1 ⊆ I := fun t ht => ⟨hL.le.trans ht.1,ht.2⟩
    have hRight : Icc 0 R ⊆ I := fun t ht => ⟨ht.1,ht.2.trans hR.le⟩
    have hA : IsCompact (f i '' Icc L 1) :=
      isCompact_Icc.image_of_continuousOn ((hc i).mono hLeft)
    have hB : IsCompact (f i '' Icc 0 R) :=
      isCompact_Icc.image_of_continuousOn ((hc i).mono hRight)
    have h0 : f i 0 ∉ f i '' Icc L 1 := by
      rintro ⟨t,ht,he⟩
      have hzero := hi i (hLeft ht) zero_mem_I he
      exact (not_lt_of_ge ht.1) (hzero ▸ hL)
    have h1 : f i 1 ∉ f i '' Icc 0 R := by
      rintro ⟨t,ht,he⟩
      have hone := hi i (hRight ht) one_mem_I he
      exact (not_lt_of_ge ht.2) (hone ▸ hR)
    obtain ⟨a,ha,hA'⟩ := Metric.isOpen_iff.mp hA.isClosed.isOpen_compl (f i 0) h0
    obtain ⟨b,hb,hB'⟩ := Metric.isOpen_iff.mp hB.isClosed.isOpen_compl (f i 1) h1
    have hEnds : f i 0 ≠ f i 1 := fun e => zero_ne_one (hi i zero_mem_I one_mem_I e)
    let d := dist (f i 0) (f i 1)
    have hd : 0 < d := dist_pos.mpr hEnds
    let r := min (min a b) d / 3
    have hmin : 0 < min (min a b) d := lt_min (lt_min ha hb) hd
    have hr : 0 < r := div_pos hmin (by norm_num)
    have hra : r < a := by dsimp [r]; linarith [min_le_left (min a b) d,min_le_left a b]
    have hrb : r < b := by dsimp [r]; linarith [min_le_left (min a b) d,min_le_right a b]
    have hrd : 2*r < d := by dsimp [r]; linarith [min_le_right (min a b) d]
    refine ⟨r,hr,Set.disjoint_left.mpr ?_,?_,?_⟩
    · intro x hx hy
      have hx' := mem_closedBall.mp hx
      have hy' := mem_closedBall.mp hy
      have hh := dist_triangle (f i 0) x (f i 1)
      rw [dist_comm (f i 0) x] at hh
      dsimp [d] at hrd
      linarith
    · intro t ht hsmall
      by_contra! h
      exact (hA' (mem_ball.mpr (hsmall.trans_lt hra))) ⟨t,⟨h,ht.2⟩,rfl⟩
    · intro t ht hsmall
      by_contra! h
      exact (hB' (mem_ball.mpr (hsmall.trans_lt hrb))) ⟨t,⟨ht.1,h⟩,rfl⟩
  obtain ⟨ε,hε,hall⟩ := exists_pos_forall_of_finite (finite_univ : (univ : Set ι).Finite)
    (P := P) (fun i _ _ _ hrs h => down i hrs h) (fun i _ => one i)
  exact ⟨ε,hε,fun _ _ hrs i => down i hrs (hall i (mem_univ _))⟩

/-- A continuous preconnected trace that meets a closed disk only at
one point and reaches outside meets the disk at exactly its metric sphere. -/
theorem dist_eq_radius_of_one_contact {K : Set Plane} (hc : IsPreconnected K)
    {p q c : Plane} {r : ℝ} (hp : p ∈ K) (hq : q ∈ K)
    (hpr : dist p c ≤ r) (hqr : r < dist q c)
    (hs : ∀ x ∈ K, dist x c ≤ r → x=p) : dist p c = r := by
  obtain ⟨x,hx,he⟩ := hc.intermediate_value hp hq
    ((continuous_id.dist continuous_const).continuousOn : ContinuousOn (fun x : Plane => dist x c) K)
    (show r ∈ Icc (dist p c) (dist q c) from ⟨hpr,hqr.le⟩)
  exact (hs _ hx he.le) ▸ he

/-- The two ordered extremal cuts are unique; this specification is
geometric, and does not assume a simple or polygonal approximation. -/
structure RoundTrim (f : ℝ → Plane) (r : ℝ) (u v : ℝ) : Prop where
  left_mem : u ∈ I
  right_mem : v ∈ I
  ordered : u < v
  left_dist : dist (f u) (f 0) = r
  right_dist : dist (f v) (f 1) = r
  last : ∀ t ∈ I, dist (f t) (f 0) ≤ r → t ≤ u
  first : ∀ t ∈ I, dist (f t) (f 1) ≤ r → v ≤ t

theorem RoundTrim.unique {f : ℝ → Plane} {r u v u' v' : ℝ}
    (h : RoundTrim f r u v) (h' : RoundTrim f r u' v') : u=u' ∧ v=v' :=
  ⟨le_antisymm (h'.last u h.left_mem h.left_dist.le) (h.last u' h'.left_mem h'.left_dist.le),
   le_antisymm (h.first v' h'.right_mem h'.right_dist.le)
     (h'.first v h.right_mem h.right_dist.le)⟩

/-- Every plane isometry preserves the same two actual trim parameters. -/
theorem RoundTrim.transform {f : ℝ → Plane} {r u v : ℝ}
    (h : RoundTrim f r u v) (g : Plane ≃ᵢ Plane) :
    RoundTrim (fun t => g (f t)) r u v := by
  refine ⟨h.left_mem,h.right_mem,h.ordered,?_,?_,?_,?_⟩
  · simpa only [g.isometry.dist_eq] using h.left_dist
  · simpa only [g.isometry.dist_eq] using h.right_dist
  · simpa only [g.isometry.dist_eq] using h.last
  · simpa only [g.isometry.dist_eq] using h.first

/-- Reversing an arc interchanges the two physical cuts. -/
theorem RoundTrim.reverse {f : ℝ → Plane} {r u v : ℝ} (h : RoundTrim f r u v) :
    RoundTrim (fun t => f (1-t)) r (1-v) (1-u) := by
  have hv := h.right_mem
  have hu := h.left_mem
  refine ⟨⟨by linarith [hv.2],by linarith [hv.1]⟩,
    ⟨by linarith [hu.2],by linarith [hu.1]⟩,by linarith [h.ordered],?_,?_,?_,?_⟩
  · simpa using h.right_dist
  · simpa using h.left_dist
  · intro t ht hd
    have hs : (1-t) ∈ I := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hf := h.first (1-t) hs (by simpa using hd)
    linarith
  · intro t ht hd
    have hs : (1-t) ∈ I := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hf := h.last (1-t) hs (by simpa using hd)
    linarith

/-- Existence of the intrinsic, orientation-compatible trim at a radius
that separates the two kinds of endpoint visits. -/
theorem exists_round_trim {f : ℝ → Plane} (hc : ContinuousOn f I) {r : ℝ} (hr : 0 < r)
    (hd : Disjoint (closedBall (f 0) r) (closedBall (f 1) r))
    {L R : ℝ} (hLR : L ≤ R)
    (hL : ∀ t ∈ I, dist (f t) (f 0) ≤ r → t < L)
    (hR : ∀ t ∈ I, dist (f t) (f 1) ≤ r → R < t) :
    ∃ u v, RoundTrim f r u v ∧ u < L ∧ R < v := by
  obtain ⟨u,hu,_,hp,ha⟩ := exists_last_mem hc isClosed_closedBall zero_mem_I
    (mem_closedBall_self hr.le : f 0 ∈ closedBall (f 0) r)
  obtain ⟨v,hv,_,hq,hb⟩ := exists_first_mem hc isClosed_closedBall one_mem_I
    (mem_closedBall_self hr.le : f 1 ∈ closedBall (f 1) r)
  have huL := hL u hu hp
  have hRv := hR v hv hq
  have huv : u<v := lt_trans huL (lt_of_le_of_lt hLR hRv)
  have Last : ∀ t ∈ I, dist (f t) (f 0) ≤ r → t ≤ u :=
    fun t ht hh => le_of_not_gt fun hgt => ha t ht hgt hh
  have First : ∀ t ∈ I, dist (f t) (f 1) ≤ r → v ≤ t :=
    fun t ht hh => le_of_not_gt fun hgt => hb t ht hgt hh
  let K := f '' Icc u v
  have hsub : Icc u v ⊆ I := fun _ h => ⟨hu.1.trans h.1,h.2.trans hv.2⟩
  have hk : IsPreconnected K := isPreconnected_Icc.image f (hc.mono hsub)
  have hpu : f u ∈ K := ⟨u,⟨le_rfl,huv.le⟩,rfl⟩
  have hqv : f v ∈ K := ⟨v,⟨huv.le,le_rfl⟩,rfl⟩
  have huq : r < dist (f u) (f 1) := lt_of_not_ge fun h => Set.disjoint_left.mp hd hp h
  have hvp : r < dist (f v) (f 0) := lt_of_not_ge fun h => Set.disjoint_left.mp hd h hq
  refine ⟨u,v,⟨hu,hv,huv,?_,?_,Last,First⟩,huL,hRv⟩
  · apply dist_eq_radius_of_one_contact hk hpu hqv hp hvp
    rintro x ⟨t,ht,rfl⟩ hs
    exact congrArg f (le_antisymm (Last t (hsub ht) hs) ht.1)
  · apply dist_eq_radius_of_one_contact hk hqv hpu hq huq
    rintro x ⟨t,ht,rfl⟩ hs
    exact congrArg f (le_antisymm ht.2 (First t (hsub ht) hs))

end CurvedJ3.PolyReplace

#print axioms CurvedJ3.PolyReplace.common_round_radius
#print axioms CurvedJ3.PolyReplace.exists_round_trim
#print axioms CurvedJ3.PolyReplace.RoundTrim.reverse
