import RandomPascal.Certificate
import RandomPascal.Polyhedral

/-!
# Piecewise linearity of the local gap

The raw arrangement suffices to make the gap linear on each sign cell.
Filtering, primitive normalization and ray enumeration are separate
obligations; nothing in this module assumes them complete.
-/

noncomputable section
namespace RandomPascal

def realV4 (v : V4) : R4 := ![(v.a : ℝ),(v.b : ℝ),(v.c : ℝ),(v.d : ℝ)]

def rawPlanes (c : Certificate) : List V4 :=
  [⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩,
   ⟨1,-1,0,0⟩,⟨0,1,-1,0⟩,⟨0,0,1,-1⟩] ++
  c.terms.toList.flatMap (fun t => termPlanes t.v ++ termPlanes t.w)

theorem planes_eq_raw (c : Certificate) :
    planes c = (((rawPlanes c).map normalize).filter relevantPlane).eraseDups.toArray := rfl

def FixedSign (s : Set R4) (g : R4 → ℝ) : Prop :=
  (∀ x ∈ s, 0 ≤ g x) ∨ (∀ x ∈ s, g x ≤ 0)

def LinearOn (s : Set R4) (g : R4 → ℝ) : Prop :=
  ∃ v : R4, ∀ x ∈ s, g x = dot4 v x

theorem linearOn_dot (s : Set R4) (v : R4) : LinearOn s (dot4 v) :=
  ⟨v, fun _ _ => rfl⟩

theorem linearOn_zero (s : Set R4) : LinearOn s (fun _ => 0) := by
  refine ⟨0, ?_⟩
  intro x _
  simp [dot4]

theorem LinearOn.add {s : Set R4} {f g : R4 → ℝ}
    (hf : LinearOn s f) (hg : LinearOn s g) :
    LinearOn s (fun x => f x+g x) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  refine ⟨u+v, fun x hx => ?_⟩
  change f x + g x = dot4 (u+v) x
  rw [hu x hx, hv x hx]
  simp [dot4, Pi.add_apply] <;> ring

theorem LinearOn.scale {s : Set R4} {f : R4 → ℝ} (hf : LinearOn s f) (a : ℝ) :
    LinearOn s (fun x => a*f x) := by
  obtain ⟨u, hu⟩ := hf
  refine ⟨a • u, fun x hx => ?_⟩
  change a * f x = dot4 (a • u) x
  rw [hu x hx]
  simp [dot4, Pi.smul_apply, smul_eq_mul] <;> ring

theorem LinearOn.congr {s : Set R4} {f g : R4 → ℝ} (hf : LinearOn s f)
    (he : ∀ x ∈ s, f x = g x) : LinearOn s g := by
  obtain ⟨u, hu⟩ := hf
  exact ⟨u, fun x hx => (he x hx).symm.trans (hu x hx)⟩

theorem LinearOn.sub {s : Set R4} {f g : R4 → ℝ}
    (hf : LinearOn s f) (hg : LinearOn s g) :
    LinearOn s (fun x => f x-g x) :=
  (hf.add (hg.scale (-1))).congr (fun x _ => by ring)

theorem LinearOn.abs {s : Set R4} {f : R4 → ℝ}
    (hf : LinearOn s f) (hs : FixedSign s f) :
    LinearOn s (fun x => |f x|) := by
  rcases hs with hp | hn
  · exact hf.congr fun x hx => (abs_of_nonneg (hp x hx)).symm
  · exact (hf.scale (-1)).congr fun x hx => by
      rw [abs_of_nonpos (hn x hx)]
      ring

theorem linearOn_coord (s : Set R4) (i : Fin 4) : LinearOn s (fun x => x i) := by
  refine ⟨fun j => if i = j then 1 else 0, ?_⟩
  intro x _
  fin_cases i <;> simp [dot4]

theorem linearOn_fold (s : Set R4) (ts : List Term) (g : Term → R4 → ℝ)
    (hg : ∀ t ∈ ts, LinearOn s (g t)) :
    LinearOn s (fun x => ts.foldr (fun t acc => g t x+acc) 0) := by
  induction ts with
  | nil => exact linearOn_zero s
  | cons t ts ih =>
    exact (hg t (by simp)).add (ih (fun u hu => hg u (by simp [hu])))

/-- The three coordinate functions and all absolute forms needed by
the potential are linear on the chosen cell. -/
theorem potential_linearOn (cert : Certificate) (s : Set R4) (a b c : R4 → ℝ)
    (ha : LinearOn s a) (hb : LinearOn s b) (hc : LinearOn s c)
    (ht : ∀ t ∈ cert.terms.toList,
      LinearOn s (fun x => |realDot t.v (a x) (b x) (c x)|) ∧
      LinearOn s (fun x => |realDot t.w (a x) (b x) (c x)|)) :
    LinearOn s (fun x => potential cert (a x) (b x) (c x)) := by
  have hbase := ((ha.add hb).add hc).scale (1/3)
  have hterms := linearOn_fold s cert.terms.toList
    (fun t x => (t.f : ℝ) * (|realDot t.v (a x) (b x) (c x)| +
      |realDot t.w (a x) (b x) (c x)|) / (2*100000))
    (fun t hm => (((ht t hm).1.add (ht t hm).2).scale ((t.f : ℝ)/(2*100000))).congr
      (fun x _ => by ring))
  exact (hbase.add hterms).congr (fun x _ => by unfold potential; ring)

theorem correction_linearOn (cert : Certificate) (s : Set R4) (a b c : R4 → ℝ)
    (ha : LinearOn s a) (hc : LinearOn s c)
    (ht : ∀ t ∈ cert.terms.toList,
      LinearOn s (fun x => |realDot t.v (a x) (b x) (c x)|) ∧
      LinearOn s (fun x => |realDot t.w (a x) (b x) (c x)|)) :
    LinearOn s (fun x => correction cert (a x) (b x) (c x)) := by
  have hbase := (ha.sub hc).scale ((cert.h0 : ℝ)/100000)
  have hterms := linearOn_fold s cert.terms.toList
    (fun t x => (t.h : ℝ) * (|realDot t.v (a x) (b x) (c x)| -
      |realDot t.w (a x) (b x) (c x)|) / 100000)
    (fun t hm => (((ht t hm).1.sub (ht t hm).2).scale ((t.h : ℝ)/100000)).congr
      (fun x _ => by ring))
  exact (hbase.add hterms).congr (fun x _ => by unfold correction; ring)

def RawStable (cert : Certificate) (s : Set R4) : Prop :=
  ∀ u ∈ rawPlanes cert, FixedSign s (dot4 (realV4 u))

theorem raw_mem_term (cert : Certificate) (t : Term) (ht : t ∈ cert.terms.toList)
    (u : V4) (hu : u ∈ termPlanes t.v ∨ u ∈ termPlanes t.w) :
    u ∈ rawPlanes cert := by
  apply List.mem_append.mpr
  right
  exact List.mem_flatMap.mpr ⟨t, ht, List.mem_append.mpr hu⟩

theorem input_forms (cert : Certificate) (s : Set R4) (hs : RawStable cert s)
    (t : Term) (ht : t ∈ cert.terms.toList) (v : V3) (hv : v = t.v ∨ v = t.w) :
    LinearOn s (fun x => |realDot v (x 0) (x 1) (x 2)|) ∧
    LinearOn s (fun x => |realDot v (x 1) (x 2) (x 3)|) := by
  have hmem (u : V4) (hu : u ∈ termPlanes v) : u ∈ rawPlanes cert := by
    apply raw_mem_term cert t ht
    rcases hv with rfl | rfl
    · exact Or.inl hu
    · exact Or.inr hu
  let l : V4 := ⟨v.a,v.b,v.c,0⟩
  let r : V4 := ⟨0,v.a,v.b,v.c⟩
  have hl := (linearOn_dot s (realV4 l)).abs (hs l (hmem l (by simp [l, termPlanes])))
  have hr := (linearOn_dot s (realV4 r)).abs (hs r (hmem r (by simp [r, termPlanes])))
  constructor
  · apply hl.congr
    intro x _
    simp [l, realV4, dot4, realDot]
  · apply hr.congr
    intro x _
    simp [r, realV4, dot4, realDot]

def branchReal (e : Fin 3) (a b : ℝ) : ℝ :=
  if e.val = 0 then a+b else if e.val = 1 then a-b else b-a

theorem branch_linear (s : Set R4) (e : Fin 3) (i j : Fin 4) :
    LinearOn s (fun x => branchReal e (x i) (x j)) := by
  fin_cases e
  · exact (linearOn_coord s i).add (linearOn_coord s j)
  · exact (linearOn_coord s i).sub (linearOn_coord s j)
  · exact (linearOn_coord s j).sub (linearOn_coord s i)

/- 27 branch combinations exhaust all possible sign choices. -/
set_option maxHeartbeats 0 in
theorem outputPlane_real (w : V3) (i j k : Fin 3) (x : R4) :
    dot4 (realV4 (outputPlane w (i.val+3*j.val+9*k.val))) x =
      realDot w (branchReal i (x 0) (x 1)) (branchReal j (x 1) (x 2))
        (branchReal k (x 2) (x 3)) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [outputPlane, branchSign, branchReal, realV4, dot4, realDot] <;>
    push_cast <;> ring

theorem output_forms (cert : Certificate) (s : Set R4) (hs : RawStable cert s)
    (t : Term) (ht : t ∈ cert.terms.toList) (w : V3) (hw : w = t.v ∨ w = t.w)
    (i j k : Fin 3) :
    LinearOn s (fun x => |realDot w (branchReal i (x 0) (x 1))
      (branchReal j (x 1) (x 2)) (branchReal k (x 2) (x 3))|) := by
  let n := i.val+3*j.val+9*k.val
  let u := outputPlane w n
  have hn : n < 27 := by dsimp [n]; omega
  have hu : u ∈ termPlanes w := by
    unfold termPlanes
    apply List.mem_append.mpr
    right
    exact List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩
  have hmem : u ∈ rawPlanes cert := by
    apply raw_mem_term cert t ht
    rcases hw with rfl | rfl
    · exact Or.inl hu
    · exact Or.inr hu
  apply ((linearOn_dot s (realV4 u)).abs (hs u hmem)).congr
  intro x _
  rw [outputPlane_real]

theorem output_potential_linear (cert : Certificate) (s : Set R4)
    (hs : RawStable cert s) (i j k : Fin 3) :
    LinearOn s (fun x => potential cert (branchReal i (x 0) (x 1))
      (branchReal j (x 1) (x 2)) (branchReal k (x 2) (x 3))) :=
  potential_linearOn cert s _ _ _ (branch_linear s i 0 1)
    (branch_linear s j 1 2) (branch_linear s k 2 3) fun t ht =>
      ⟨output_forms cert s hs t ht t.v (Or.inl rfl) i j k,
       output_forms cert s hs t ht t.w (Or.inr rfl) i j k⟩

theorem diff_fixedSign (cert : Certificate) (s : Set R4) (hs : RawStable cert s) :
    FixedSign s (fun x => x 0-x 1) ∧ FixedSign s (fun x => x 1-x 2) ∧
      FixedSign s (fun x => x 2-x 3) := by
  have h1 := hs ⟨1,-1,0,0⟩ (by simp [rawPlanes])
  have h2 := hs ⟨0,1,-1,0⟩ (by simp [rawPlanes])
  have h3 := hs ⟨0,0,1,-1⟩ (by simp [rawPlanes])
  simpa [FixedSign, realV4, dot4, sub_eq_add_neg] using And.intro h1 (And.intro h2 h3)

theorem exists_diff_branch (s : Set R4) (i j : Fin 4)
    (h : FixedSign s (fun x => x i-x j)) :
    ∃ e : Fin 3, ∀ x ∈ s, branchReal e (x i) (x j) = |x i-x j| := by
  rcases h with hp | hn
  · refine ⟨1, fun x hx => ?_⟩
    simp [branchReal, abs_of_nonneg (hp x hx)]
  · refine ⟨2, fun x hx => ?_⟩
    simp [branchReal, abs_of_nonpos (hn x hx)]
    <;> ring

theorem linearOn_mix {s : Set R4} {f g : R4 → ℝ} (p : ℝ)
    (hf : LinearOn s f) (hg : LinearOn s g) :
    LinearOn s (fun x => mix p (f x) (g x)) :=
  (hf.scale p).add (hg.scale (1-p))

theorem gap_linearOn (cert : Certificate) (s : Set R4)
    (hs : RawStable cert s) (p q r : ℝ) :
    LinearOn s (fun x => gap (potential cert) (correction cert) p q r
      (x 0) (x 1) (x 2) (x 3)) := by
  obtain ⟨h01, h12, h23⟩ := diff_fixedSign cert s hs
  obtain ⟨i, hi⟩ := exists_diff_branch s 0 1 h01
  obtain ⟨j, hj⟩ := exists_diff_branch s 1 2 h12
  obtain ⟨k, hk⟩ := exists_diff_branch s 2 3 h23
  have hl (t : Term) (ht : t ∈ cert.terms.toList) :
      LinearOn s (fun x => |realDot t.v (x 0) (x 1) (x 2)|) ∧
      LinearOn s (fun x => |realDot t.w (x 0) (x 1) (x 2)|) :=
    ⟨(input_forms cert s hs t ht t.v (Or.inl rfl)).1,
     (input_forms cert s hs t ht t.w (Or.inr rfl)).1⟩
  have hr (t : Term) (ht : t ∈ cert.terms.toList) :
      LinearOn s (fun x => |realDot t.v (x 1) (x 2) (x 3)|) ∧
      LinearOn s (fun x => |realDot t.w (x 1) (x 2) (x 3)|) :=
    ⟨(input_forms cert s hs t ht t.v (Or.inl rfl)).2,
     (input_forms cert s hs t ht t.w (Or.inr rfl)).2⟩
  have hL := potential_linearOn cert s _ _ _ (linearOn_coord s 0)
    (linearOn_coord s 1) (linearOn_coord s 2) hl
  have hR := potential_linearOn cert s _ _ _ (linearOn_coord s 1)
    (linearOn_coord s 2) (linearOn_coord s 3) hr
  have hHL := correction_linearOn cert s _ _ _ (linearOn_coord s 0) (linearOn_coord s 2) hl
  have hHR := correction_linearOn cert s _ _ _ (linearOn_coord s 1) (linearOn_coord s 3) hr
  have ho := output_potential_linear cert s hs
  have hE := linearOn_mix p
    (linearOn_mix q (linearOn_mix r (ho 0 0 0) (ho 0 0 k))
      (linearOn_mix r (ho 0 j 0) (ho 0 j k)))
    (linearOn_mix q (linearOn_mix r (ho i 0 0) (ho i 0 k))
      (linearOn_mix r (ho i j 0) (ho i j k)))
  apply (((hE.sub ((hL.add hR).scale (1/2))).add hHL).sub hHR).congr
  intro x hx
  simp only [branchReal, Fin.val_zero, if_true] at *
  rw [hi x hx, hj x hx, hk x hx]
  unfold gap expect3
  ring

end RandomPascal
