import OMAReductions.R_oeis_a110312_R1

/-!
Four-piece Dudeney witness, exact convex-hull geometry.
Based on the construction in Demaine–Kamata–Uehara (ITCS 2026, Fig. 1)
and the coordinate derivation in E/README.md, commit
7ffbffbe10928b4395de8a715ecbb4f46d9c552a.
The common change of scale is a coordinate normalization, not an allowed
rescaling of individual pieces.
-/

namespace A110312Four
open Set Real OMA.S_oeis_a110312
noncomputable section

def tri (a b c : P) : Set P := convexHull ℝ {a,b,c}

def blend (a b : P) (t : ℝ) : P := (1-t) • a + t • b

theorem blend_mem (a b : P) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    blend a b t ∈ segment ℝ a b := by
  exact ⟨1-t,t,sub_nonneg.mpr ht',ht,by ring,rfl⟩

theorem segment_blend (a b : P) {x : P} (hx : x ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = blend a b t := by
  obtain ⟨u,t,hu,ht,huv,rfl⟩ := hx
  refine ⟨t,ht,by linarith,?_⟩
  have he : u = 1-t := by linarith
  simp [blend,he]

/-- A point on a closed segment splits it into two closed segments. -/
theorem segment_split (a b m : P) (hm : m ∈ segment ℝ a b) :
    segment ℝ a b = segment ℝ a m ∪ segment ℝ m b := by
  obtain ⟨t,ht0,ht1,rfl⟩ := segment_blend a b hm
  apply Subset.antisymm
  · intro x hx
    obtain ⟨u,hu0,hu1,rfl⟩ := segment_blend a b hx
    by_cases h : u ≤ t
    · apply Or.inl
      by_cases ht : t = 0
      · have hu : u = 0 := by linarith
        simp [ht,hu,blend]
      · have ht' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        have hv0 : 0 ≤ u/t := div_nonneg hu0 ht0
        have hv1 : u/t ≤ 1 := (div_le_iff₀ ht').mpr (by linarith)
        have he : blend a b u = blend a (blend a b t) (u/t) := by
          apply PiLp.ext
          intro i
          simp only [blend,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
          field_simp [ht]
          ring
        rw [he]
        exact blend_mem _ _ hv0 hv1
    · apply Or.inr
      have ht' : t < 1 := by linarith
      have hn : 1-t ≠ 0 := by linarith
      have hv0 : 0 ≤ (u-t)/(1-t) := div_nonneg (by linarith) (by linarith)
      have hv1 : (u-t)/(1-t) ≤ 1 := (div_le_iff₀ (by linarith : 0 < 1-t)).mpr (by linarith)
      have he : blend a b u = blend (blend a b t) b ((u-t)/(1-t)) := by
        apply PiLp.ext
        intro i
        simp only [blend,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
        field_simp [hn]
        ring
      rw [he]
      exact blend_mem _ _ hv0 hv1
  · apply union_subset
    · exact (convex_segment a b).segment_subset (left_mem_segment ℝ a b) (blend_mem _ _ ht0 ht1)
    · exact (convex_segment a b).segment_subset (blend_mem _ _ ht0 ht1) (right_mem_segment ℝ a b)

theorem tri_cyclic (a b c : P) : tri a b c = tri b c a := by
  unfold tri
  congr 1
  ext x
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

theorem tri_swap (a b c : P) : tri a b c = tri a c b := by
  unfold tri
  congr 1
  ext x
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

/-- Splitting the opposite edge divides a triangle exactly. -/
theorem tri_split (a b c m : P) (hm : m ∈ segment ℝ b c) :
    tri a b c = tri a b m ∪ tri a m c := by
  unfold tri
  rw [← convexJoin_singleton_segment,segment_split b c m hm,convexJoin_union_right,
    convexJoin_singleton_segment,convexJoin_singleton_segment]

/-- The two triangulations of a quadrilateral agree whenever the diagonals meet.
No nondegeneracy assumption is needed for the set equality. -/
theorem diagonal_flip (a b c d o : P)
    (h1 : o ∈ segment ℝ a c) (h2 : o ∈ segment ℝ b d) :
    tri a b c ∪ tri a c d = tri a b d ∪ tri b c d := by
  have hb := tri_split b a c o h1
  have hd := tri_split d a c o h1
  have ha := tri_split a b d o h2
  have hc := tri_split c b d o h2
  rw [tri_cyclic a b c,tri_swap b c a,hb,
      tri_cyclic a c d,tri_cyclic c d a,hd,ha,
      tri_cyclic b c d, hc]
  have e1 : tri b a o = tri a b o := by rw [tri_cyclic b a o,tri_swap a o b]
  have e2 : tri b o c = tri c b o := (tri_cyclic c b o).symm
  have e3 : tri d a o = tri a o d := tri_cyclic _ _ _
  have e4 : tri d o c = tri c o d := by rw [tri_cyclic d o c,tri_cyclic o c d,tri_swap c d o]
  rw [e1,e2,e3,e4]
  ext x
  simp only [mem_union]
  tauto

def h : ℝ := Real.sqrt 3
def q : ℝ := (3-Real.sqrt (4*h-3))/4
def d : ℝ := (3-4*q)/2
def e : ℝ := h-d

theorem hsq : h^2=3 := Real.sq_sqrt (by norm_num)
theorem hbds : 3/2 < h ∧ h < 7/4 := by
  have hp : 0 ≤ h := Real.sqrt_nonneg _
  constructor <;> nlinarith [hsq]
theorem qbds : 1/4 < q ∧ q < 5/16 := by
  have hh := hbds
  have hn : 0 ≤ 4*h-3 := by linarith [hh.1]
  have hs := Real.sq_sqrt hn
  have hp := Real.sqrt_nonneg (4*h-3)
  have hstrong : 97/64 < h := by
    nlinarith [hsq,hh.1]
  have hu : Real.sqrt (4*h-3) < 2 := by nlinarith [hh.2]
  have hl : 7/4 < Real.sqrt (4*h-3) := by nlinarith
  unfold q
  constructor <;> linarith
theorem qpoly : 4*q^2-6*q+3=h := by
  have hn : 0 ≤ 4*h-3 := by linarith [hbds.1]
  have hs := Real.sq_sqrt hn
  unfold q
  nlinarith
theorem dbds : 0 < e ∧ e < d ∧ d < h ∧ q < e := by
  have hh := hbds
  have hq := qbds
  unfold d e
  constructor
  · linarith [hh.1,hq.1]
  constructor
  · linarith [hh.2,hq.2]
  constructor <;> linarith [hh.1,hq.1]

def L : P := !₂[-q,h*(1-q)]
def R : P := -L
def M : P := 0
def X : P := !₂[d,h/2]
def T : P := 2 • X-L
def F : P := !₂[h,0]
def Y : P := F-X
def P0 : P := !₂[d,0]
def Q0 : P := !₂[e,0]

/-- All source edge-subdivision points, in exact normalized coordinates. -/
theorem M_on_LR : M ∈ segment ℝ L R := by
  have he : M = blend L R (1/2) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [M,R,blend] <;> ring
  rw [he]
  exact blend_mem _ _ (by norm_num) (by norm_num)

theorem X_on_LT : X ∈ segment ℝ L T := by
  have he : X = blend L T (1/2) := by
    apply PiLp.ext
    intro i
    simp [T,blend,smul_eq_mul]
    ring
  rw [he]
  exact blend_mem _ _ (by norm_num) (by norm_num)

theorem F_on_TR : F ∈ segment ℝ T R := by
  have he : F = blend T R q := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [F,T,R,L,X,d,blend,smul_eq_mul]
    · nlinarith [qpoly]
    · ring
  rw [he]
  exact blend_mem _ _ (by linarith [qbds.1]) (by linarith [qbds.2])

theorem Y_on_RF : Y ∈ segment ℝ R F := by
  have he : Y = blend R T (1/2-q) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [Y,F,T,R,L,X,d,blend,smul_eq_mul]
    · nlinarith [qpoly]
    · ring
  have hy : Y = blend T R (1/2+q) := by
    rw [he]
    apply PiLp.ext
    intro i
    simp [blend,smul_eq_mul]
    ring
  have hf : F = blend T R q := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [F,T,R,L,X,d,blend,smul_eq_mul]
    · nlinarith [qpoly]
    · ring
  have hp : 0 < 1-q := by linarith [qbds.2]
  have hm : Y = blend R F ((1/2-q)/(1-q)) := by
    rw [hy,hf]
    apply PiLp.ext
    intro i
    simp only [blend,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    field_simp [ne_of_gt hp]
    ring
  rw [hm]
  exact blend_mem _ _ (div_nonneg (by linarith [qbds.2]) hp.le)
    ((div_le_iff₀ hp).mpr (by linarith))

theorem P_on_MF : P0 ∈ segment ℝ M F := by
  have hp : 0 < h := by linarith [hbds.1]
  have hd : 0 < d := lt_trans dbds.1 dbds.2.1
  have he : P0 = blend M F (d/h) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [P0,M,F,blend,smul_eq_mul,ne_of_gt hp]
  rw [he]
  exact blend_mem _ _ (div_nonneg hd.le hp.le)
    ((div_le_iff₀ hp).mpr (by linarith [dbds.2.2.1]))

theorem Q_on_MF : Q0 ∈ segment ℝ M F := by
  have hp : 0 < h := by linarith [hbds.1]
  have he : Q0 = blend M F (e/h) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [Q0,M,F,blend,smul_eq_mul,ne_of_gt hp]
  rw [he]
  exact blend_mem _ _ (div_nonneg dbds.1.le hp.le)
    ((div_le_iff₀ hp).mpr (by linarith [dbds.2.1,dbds.2.2.1]))

/-- The crossing of the two diagonals XR and MF is on both segments. -/
theorem source_diagonal_cross : ∃ o : P, o ∈ segment ℝ X R ∧ o ∈ segment ℝ M F := by
  let t : ℝ := 1/(3-2*q)
  have hd : 0 < 3-2*q := by linarith [qbds.2]
  have ht0 : 0 ≤ t := div_nonneg (by norm_num) hd.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith [qbds.2])
  let o := blend X R t
  have hoy : o 1 = 0 := by
    dsimp [o,t]
    simp [blend,X,R,L,smul_eq_mul]
    field_simp [ne_of_gt hd]
    ring
  have hox : o 0 = (1-t)*d+t*q := by
    simp [o,blend,X,R,L,smul_eq_mul]
  have hd0 : 0 < d := lt_trans dbds.1 dbds.2.1
  have hq0 : 0 < q := by linarith [qbds.1]
  have hqh : q < h := by linarith [qbds.2,hbds.1]
  have hx0 : 0 ≤ o 0 := by
    rw [hox]
    positivity
  have hx1 : o 0 ≤ h := by
    rw [hox]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr dbds.2.2.1.le),
      mul_nonneg ht0 (sub_nonneg.mpr hqh.le)]
  have hh : 0 < h := by linarith [hbds.1]
  refine ⟨o,blend_mem _ _ ht0 ht1,?_⟩
  have he : o = blend M F (o 0/h) := by
    apply PiLp.ext
    intro i
    fin_cases i
    · simp [M,F,blend,smul_eq_mul,ne_of_gt hh]
    · simpa [M,F,blend,smul_eq_mul] using hoy
  rw [he]
  exact blend_mem _ _ (div_nonneg hx0 hh.le) ((div_le_iff₀ hh).mpr (by simpa using hx1))

def A : Set P := tri X L M ∪ tri X M P0
def B : Set P := tri X P0 F ∪ tri X F T
def C : Set P := tri Y Q0 F
def D : Set P := tri M R Y ∪ tri Y M Q0

/-- Exact source-cover identity of the seven triangles in the four pieces. -/
theorem source_cover : tri L R T = A ∪ B ∪ C ∪ D := by
  obtain ⟨o,hxr,hmf⟩ := source_diagonal_cross
  have h0 := tri_split R L T X X_on_LT
  have h1 := tri_split X L R M M_on_LR
  have h2 := tri_split X R T F (by simpa [segment_symm ℝ T R] using F_on_TR)
  have hf := diagonal_flip X M R F o hxr hmf
  have h3 := tri_split X M F P0 P_on_MF
  have h4 := tri_split M R F Y Y_on_RF
  have h5 := tri_split Y M F Q0 Q_on_MF
  have e0 : tri L R T = tri R L T := by rw [tri_cyclic L R T,tri_swap R T L]
  have e1 : tri R L X = tri X L R := by rw [tri_cyclic R L X,tri_cyclic L X R,tri_swap X R L]
  have e2 : tri R X T = tri X R T := by rw [tri_cyclic R X T,tri_swap X T R]
  have e3 : tri M Y F = tri Y M F := by rw [tri_cyclic M Y F,tri_swap Y F M]
  rw [e0,h0,e1,e2,h1,h2]
  have hflip : tri X M R ∪ tri X R F = tri X M F ∪ tri M R F := hf
  unfold A B C D
  ext x
  have a0 := Set.ext_iff.mp hflip x
  have a1 := Set.ext_iff.mp h3 x
  have a2 := Set.ext_iff.mp h4 x
  rw [e3] at a2
  have a3 := Set.ext_iff.mp h5 x
  simp only [mem_union] at *
  tauto

def J : P := !₂[-e,0]
def H : P := !₂[-e,h/2]
def O : P := !₂[-e,h]
def N : P := !₂[d,h]
def K : P := !₂[d-e,h]

/-- The three nonidentity piece motions have these exact vertex images. -/
theorem rearrangement_identities :
    (2 • X-P0 = N) ∧ (2 • X-F = K) ∧ (2 • X-T = L) ∧
    (F-2 • Y = K) ∧ (Q0-2 • Y = O) ∧ (Y-2 • Y = H) ∧
    (-M = M) ∧ (-R = L) ∧ (-Y = H) ∧ (-Q0 = J) := by
  repeat' constructor
  all_goals apply PiLp.ext
  all_goals intro i
  all_goals fin_cases i <;> simp [X,P0,N,F,K,T,L,Y,Q0,O,H,M,R,J,e,smul_eq_mul] <;> ring

/-- The interior junction lies on the edge HK of the moved triangle C. -/
theorem L_on_HK : L ∈ segment ℝ H K := by
  have he : L = blend H K (1-2*q) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [L,H,K,e,d,blend,smul_eq_mul]
    · nlinarith [qpoly]
    · ring
  rw [he]
  exact blend_mem _ _ (by linarith [qbds.2]) (by linarith [qbds.1])

/-- Boundary fan groups are exactly the four rearranged pieces. The equality
uses the internal subdivision of HK at L, not numerical area comparison. -/
theorem target_fan_grouping :
    (tri L M P0 ∪ tri L P0 X) ∪ (tri L X N ∪ tri L N K) ∪
      (tri L K O ∪ tri L O H) ∪ (tri L H J ∪ tri L J M) =
    (tri L M P0 ∪ tri L P0 X) ∪ (tri L X N ∪ tri L N K) ∪
      tri O H K ∪ (tri L H J ∪ tri L J M) := by
  have hf := tri_split O H K L L_on_HK
  rw [tri_cyclic L K O,tri_cyclic K O L,tri_cyclic L O H,tri_swap O H L]
  ext x
  have hx := Set.ext_iff.mp hf x
  simp only [mem_union] at *
  tauto

end
end A110312Four
