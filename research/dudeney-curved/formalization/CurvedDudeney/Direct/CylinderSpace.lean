import CurvedDudeney.Direct.ComponentsOfStrips

/-!
Realize the remaining cylinders in a product of Euclidean spaces. At
height 0 or 1 only the physical position survives. At intermediate
heights the extra coordinates recover the owner and intrinsic point.
The connected components of the union agree with the finite graph labels.
-/
set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier.StripArcs
open Set Beta
open scoped Classical

abbrev Ambient := ℝ × Plane × Plane × ℝ

def cylinder (D : Three) (i : Fin 3) (p : Plane × ℝ) : Ambient :=
  let t := p.2
  let w := t * (1-t)
  (t, (1-t) • p.1 + t • D.motion i p.1, w • p.1, w * i.val)

theorem cylinder_continuous (D : Three) (i : Fin 3) : Continuous (cylinder D i) := by
  have h : Continuous (fun p : Plane × ℝ => D.motion i p.1) :=
    (D.motion i).continuous.comp continuous_fst
  have t : Continuous (fun p : Plane × ℝ => p.2) := continuous_snd
  have x : Continuous (fun p : Plane × ℝ => p.1) := continuous_fst
  have s : Continuous (fun p : Plane × ℝ => 1 - p.2) := continuous_const.sub t
  have w := t.mul s
  have index : Continuous (fun _ : Plane × ℝ => (i.val : ℝ)) := continuous_const
  exact t.prodMk (((s.smul x).add (t.smul h)).prodMk ((w.smul x).prodMk (w.mul index)))

theorem cylinder_zero (D : Three) (i : Fin 3) (x : Plane) :
    cylinder D i (x, 0) = (0, x, 0, 0) := by simp [cylinder]

theorem cylinder_one (D : Three) (i : Fin 3) (x : Plane) :
    cylinder D i (x, 1) = (1, D.motion i x, 0, 0) := by simp [cylinder]

variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {J : IncidenceGeometry I} {S : SkeletonCertificate F}
  {G : Finset (Band (Occ F))} {P : (system J S).straight.Pairing G} (B : StripArcs J S P)

theorem cylinder_interior {i j : Fin 3} {x y : Plane} {t : ℝ} (left : t ≠ 0) (right : t ≠ 1)
    (eq : cylinder D i (x,t) = cylinder D j (y,t)) : i = j ∧ x = y := by
  have nz := mul_ne_zero left (sub_ne_zero.mpr (Ne.symm right))
  have h : (t*(1-t)) * (i.val : ℝ) = (t*(1-t)) * (j.val : ℝ) :=
    congrArg (fun z : Ambient => z.2.2.2) eq
  have e : (t*(1-t)) • x = (t*(1-t)) • y := congrArg (fun z : Ambient => z.2.2.1) eq
  refine ⟨Fin.ext (Nat.cast_injective (R := ℝ) (mul_left_cancel₀ nz h)), ?_⟩
  have z : (t*(1-t)) • (x-y) = 0 := by rw [smul_sub, e, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_left nz)

def patch (v : B.Node) := cylinder D v.1 '' (v.2.val ×ˢ Icc (0 : ℝ) 1)
def space := ⋃ v, B.patch v

theorem patch_connected (v : B.Node) : IsConnected (B.patch v) ∧ IsCompact (B.patch v) := by
  obtain ⟨_, ne, compact, conn⟩ := (B.pieces v.1).valid _ v.2.property
  have interval : IsConnected (Icc (0 : ℝ) 1) := isConnected_Icc zero_le_one
  have base : IsConnected v.2.val := ⟨ne, conn⟩
  exact ⟨(base.prod interval).image _ (cylinder_continuous D v.1).continuousOn,
    (compact.prod isCompact_Icc).image (cylinder_continuous _ _)⟩

theorem space_compact : IsCompact B.space :=
  isCompact_iUnion fun v => (B.patch_connected v).2

theorem meets_patch (v : B.Node) (z : Bool × Plane) (mem : B.meets v z) :
    ((if z.1 then 1 else 0), z.2, 0, 0) ∈ B.patch v := by
  obtain ⟨x, hx, eq⟩ := mem
  refine ⟨(x, if z.1 then 1 else 0), ⟨hx, ?_⟩, ?_⟩
  · split <;> simp
  · cases h : z.1 <;> simp [h, cylinder_zero, cylinder_one, phaseOfBit, placementMotion] at eq ⊢ <;>
      exact eq

theorem adjacent_iff (u v : B.Node) : B.adjacent u v ↔ (B.patch u ∩ B.patch v).Nonempty := by
  constructor
  · rintro ⟨z, hu, hv⟩
    exact ⟨_, B.meets_patch u z hu, B.meets_patch v z hv⟩
  · rintro ⟨_, ⟨⟨x, t⟩, hx, rfl⟩, ⟨⟨y, s⟩, hy, eq⟩⟩
    have st : s = t := congrArg Prod.fst eq
    subst s
    by_cases l : t = 0
    · subst t
      rw [cylinder_zero, cylinder_zero] at eq
      have same : y = x := congrArg (fun z : Ambient => z.2.1) eq
      exact ⟨(false, x), ⟨x, hx.1, rfl⟩, y, hy.1, same⟩
    by_cases r : t = 1
    · subst t
      rw [cylinder_one, cylinder_one] at eq
      have same : D.motion v.1 y = D.motion u.1 x := congrArg (fun z : Ambient => z.2.1) eq
      exact ⟨(true, D.motion u.1 x), ⟨x, hx.1, rfl⟩, y, hy.1, same⟩
    exact ⟨(false, x), ⟨x, hx.1, rfl⟩, y, hy.1, (cylinder_interior l r eq).2⟩

/-- Two graph nodes have the same label exactly when their points belong
to the same connected component of the residual cylinder space. -/
theorem component_iff {u v : B.Node} {x y : Ambient} (hx : x ∈ B.patch u) (hy : y ∈ B.patch v) :
    B.component u = B.component v ↔ y ∈ connectedComponentIn B.space x := by
  have sub (w : B.Node) : B.patch w ⊆ B.space := subset_iUnion B.patch w
  constructor
  · intro eq
    choose p hp using (fun w => (B.patch_connected w).1.1)
    let cc (w : B.Node) := connectedComponentIn B.space (p w)
    have same (w : B.Node) {z : Ambient} (hz : z ∈ B.patch w) :
        cc w = connectedComponentIn B.space z :=
      connectedComponentIn_eq ((B.patch_connected w).1.2.subset_connectedComponentIn
        (hp w) (sub w) hz)
    have agree (a b : B.Node) (edge : B.adjacent a b) : cc a = cc b := by
      obtain ⟨z, ha, hb⟩ := (B.adjacent_iff a b).mp edge
      exact (same a ha).trans (same b hb).symm
    let f : B.Class → Set Ambient := Quot.lift cc agree
    have equal : cc u = cc v := congrArg f eq
    rw [← same u hx, equal, same v hy]
    exact mem_connectedComponentIn (sub v hy)
  · intro conn
    by_contra ne
    let U := ⋃ a : {a : B.Node // B.component a = B.component u}, B.patch a.val
    let V := ⋃ a : {a : B.Node // B.component a ≠ B.component u}, B.patch a.val
    have cu : IsClosed U := isClosed_iUnion_of_finite fun a => (B.patch_connected a.val).2.isClosed
    have cv : IsClosed V := isClosed_iUnion_of_finite fun a => (B.patch_connected a.val).2.isClosed
    have cover : B.space ⊆ U ∪ V := by
      intro z hz
      obtain ⟨a, ha⟩ := mem_iUnion.mp hz
      by_cases h : B.component a = B.component u
      · exact .inl (mem_iUnion.mpr ⟨⟨a, h⟩, ha⟩)
      · exact .inr (mem_iUnion.mpr ⟨⟨a, h⟩, ha⟩)
    obtain ⟨z, _, uz, vz⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn U V
      cu cv ((connectedComponentIn_subset B.space x).trans cover)
      ⟨x, mem_connectedComponentIn (sub u hx), mem_iUnion.mpr ⟨⟨u, rfl⟩, hx⟩⟩
      ⟨y, conn, mem_iUnion.mpr ⟨⟨v, Ne.symm ne⟩, hy⟩⟩
    obtain ⟨a, ha⟩ := mem_iUnion.mp uz
    obtain ⟨b, hb⟩ := mem_iUnion.mp vz
    have edge := (B.adjacent_iff b.val a.val).mpr ⟨z, hb, ha⟩
    have eq : B.component b.val = B.component a.val := Quot.sound edge
    exact b.property (eq.trans a.property)

end CurvedDudeney.Direct.Carrier.StripArcs
