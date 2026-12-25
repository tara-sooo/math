import CurvedJ3.CellLedger
import Mathlib.Tactic.Linarith

/-!
# An unsigned angle suffices for the integer classification

The two resources on an *actual* component need not satisfy the signed real
angle formula used in the old certificate.  An integral angle difference and
one parity suffice.  Reallocate a component's combined resource between two
virtual columns; the global sums of the two columns are automatically equal.
The operation preserves both rim tip counts, refined flats, and χ.
-/
namespace CurvedJ3.CellLedger

/-- Products clear all denominators. No sign for an individual turn is used. -/
def WeakAngle (m n : ℕ) (a : Cell) : Prop :=
  ∃ d : ℤ, d*((m:ℤ)*n) = 2*((a.r:ℤ)*n - (a.v:ℤ)*m) ∧
    d%2 = ((a.p:ℤ)+a.q)%2

structure WeakValid (m n : ℕ) (a : Cell) : Prop where
  weakAngle : WeakAngle m n a
  bound : BoundaryCount a ≤ Resource a + 2
  parity : BoundaryCount a % 2 = Resource a % 2
  visit : 0 < BoundaryCount a
  tipFree : a.r + a.v = 0 → BoundaryCount a ≤ Resource a

/-- The two (virtual) resources are invisible except through their sum.
The retained integers determine twice the Euler characteristic. -/
def shape (a : Cell) : ℕ × ℕ × ℕ × ℕ := (a.r,a.v,a.w,Resource a)

private theorem virtualColumns {s : ℕ} {d : ℤ} (hl : -(s:ℤ) ≤ d)
    (hr : d ≤ (s:ℤ)) (hp : d%2=(s:ℤ)%2) :
    ∃ p q : ℕ, p+q=s ∧ (q:ℤ)-p=d := by
  refine ⟨(((s:ℤ)-d)/2).toNat,(((s:ℤ)+d)/2).toNat,?_,?_⟩ <;> omega

private theorem reallocate {m n : ℕ} (hm : 3≤m) (hn : 3≤n) {a : Cell}
    (h : WeakValid m n a) (hr : a.r≤m) (hv : a.v≤n) :
    ∃ b : Cell, b.r=a.r ∧ b.v=a.v ∧ b.w=a.w ∧ Resource b=Resource a ∧ Valid m n b := by
  obtain ⟨d,hd,hpar⟩ := h.weakAngle
  have mpos : 0<(m:ℤ) := by exact_mod_cast (by omega : 0<m)
  have npos : 0<(n:ℤ) := by exact_mod_cast (by omega : 0<n)
  have mnpos : 0<(m:ℤ)*n := mul_pos mpos npos
  have rlim : (a.r:ℤ)*n ≤ (m:ℤ)*n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hr) npos.le
  have vlim : (a.v:ℤ)*m ≤ (m:ℤ)*n := by
    rw [mul_comm (m:ℤ) (n:ℤ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) mpos.le
  have rpos : (0:ℤ) ≤ (a.r:ℤ)*n := by positivity
  have vpos : (0:ℤ) ≤ (a.v:ℤ)*m := by positivity
  have lim : -2 ≤ d ∧ d≤2 := by
    constructor
    · by_contra! hz
      have e := mul_lt_mul_of_pos_right hz mnpos
      nlinarith only [hd,e,rlim,vlim,rpos,vpos]
    · by_contra! hz
      have e := mul_lt_mul_of_pos_right hz mnpos
      nlinarith only [hd,e,rlim,vlim,rpos,vpos]
  let s := Resource a
  have hp : d%2=(s:ℤ)%2 := by simpa [s,Resource] using hpar
  have hz : s=0 → d=0 := by
    intro hs
    have hb := h.bound
    change a.r+a.v+a.w≤s+2 at hb
    have rr : (a.r:ℤ)*n < (m:ℤ)*n :=
      mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : a.r < m)) npos
    have vv : (a.v:ℤ)*m < (m:ℤ)*n := by
      rw [mul_comm (m:ℤ) (n:ℤ)]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : a.v<n)) mpos
    have negl : d≠-2 := by rintro rfl; nlinarith only [hd,vv,rpos]
    have posr : d≠2 := by rintro rfl; nlinarith only [hd,rr,vpos]
    omega
  obtain ⟨P,Q,hs,he⟩ := virtualColumns (s:=s) (d:=d) (by omega) (by omega) hp
  refine ⟨⟨a.r,a.v,P,Q,a.w⟩,rfl,rfl,rfl,hs,?_⟩
  constructor
  · unfold Angle; dsimp
    have e : (P:ℤ)*((m:ℤ)*n)+2*a.r*n = (Q:ℤ)*((m:ℤ)*n)+2*a.v*m := by
      rw [← he] at hd
      nlinarith only [hd]
    exact_mod_cast e
  · change BoundaryCount a ≤ P+Q+2
    rw [hs]; exact h.bound
  · change BoundaryCount a % 2 = (P+Q)%2
    rw [hs]; exact h.parity
  · exact h.visit
  · change a.r+a.v=0 → BoundaryCount a ≤ P+Q
    rw [hs]; exact h.tipFree

private theorem memLe {a : Cell} {L : List Cell} (f : Cell→ℕ)
    (ha : a ∈ L) : f a ≤ total f L := by
  induction L with
  | nil => simp at ha
  | cons b l ih =>
    simp only [total_cons]
    rcases List.mem_cons.mp ha with he|he
    · subst b; omega
    · have := ih he; omega

private theorem allocatedList {m n : ℕ} (hm : 3≤m) (hn : 3≤n) (L : List Cell)
    (hval : ∀ a ∈ L, WeakValid m n a) (hlim : ∀ a ∈ L, a.r≤m ∧ a.v≤n) :
    ∃ K : List Cell, K.map shape=L.map shape ∧
      (∀ a ∈ K, Valid m n a) ∧ total Cell.r K=total Cell.r L ∧
      total Cell.v K=total Cell.v L ∧
      total Cell.p K+total Cell.q K=total Cell.p L+total Cell.q L := by
  induction L with
  | nil => exact ⟨[],rfl,by simp,rfl,rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨b,br,bv,bw,bs,bb⟩ := reallocate hm hn (hval a (by simp))
      (hlim a (by simp)).1 (hlim a (by simp)).2
    obtain ⟨K,ks,kv,kr,kl,kpq⟩ := ih (fun x hx => hval x (by simp [hx]))
      (fun x hx => hlim x (by simp [hx]))
    have ba : shape b=shape a := by simp only [shape,br,bv,bw,bs]
    refine ⟨b::K, by simp [ba,ks],?_,by simp [br,kr],by simp [bv,kl],?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact h ▸ bb
      · exact kv x h
    · unfold Resource at bs
      simp only [total_cons]
      omega

private theorem totalAngle {m n : ℕ} (K : List Cell) (hval : ∀ a ∈ K, Valid m n a) :
    total Cell.p K*(m*n)+2*total Cell.r K*n =
      total Cell.q K*(m*n)+2*total Cell.v K*m := by
  induction K with
  | nil => simp
  | cons a l ih =>
    have h := (hval a (by simp)).angle
    unfold Angle at h
    have e := ih (fun x hx => hval x (by simp [hx]))
    simp only [total_cons,Nat.add_mul,Nat.mul_add]
    omega

/-- Any true weak-angle ledger over complete regular rims lifts to the
strong-angle arithmetic certificate. Only the *virtual* columns need obey
the exact signed equation; no measured turn for an arc is assumed. -/
theorem weak_to_virtual {m n t : ℕ} (hm : 3≤m) (hn : 3≤n) (L : List Cell)
    (hval : ∀ a ∈ L, WeakValid m n a)
    (hr : total Cell.r L=m) (hv : total Cell.v L=n)
    (hs : total Cell.p L+total Cell.q L=t+t) :
    ∃ K : List Cell, K.map shape=L.map shape ∧ (∀ a ∈ K, Valid m n a) ∧
      total Cell.r K=m ∧ total Cell.v K=n ∧ total Cell.p K=t ∧ total Cell.q K=t := by
  obtain ⟨K,hsh,hval',hr',hv',hres⟩ := allocatedList hm hn L hval
    (fun a ha => ⟨hr ▸ memLe Cell.r ha,hv ▸ memLe Cell.v ha⟩)
  rw [hr] at hr'
  rw [hv] at hv'
  have e := totalAngle K hval'
  rw [hr',hv'] at e
  have hsym : 2*m*n=2*n*m := by ring
  rw [hsym] at e
  have hmul : total Cell.p K*(m*n)=total Cell.q K*(m*n) := by omega
  have heq := Nat.eq_of_mul_eq_mul_left (by positivity : 0<m*n)
    (by simpa [Nat.mul_comm] using hmul : (m*n)*total Cell.p K=(m*n)*total Cell.q K)
  exact ⟨K,hsh,hval',hr',hv',by omega,by omega⟩

theorem negative_of_shapes {L K : List Cell} (h : K.map shape = L.map shape)
    (hn : ∃ a ∈ L, Negative a) : ∃ a ∈ K, Negative a := by
  obtain ⟨a,ha,hh⟩ := hn
  have hsa : shape a ∈ K.map shape := h ▸ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  obtain ⟨b,hb,heq⟩ := List.mem_map.mp hsa
  refine ⟨b,hb,?_⟩
  simp only [shape,Prod.mk.injEq] at heq
  rcases heq with ⟨br,bv,bw,bs⟩
  simpa [Negative,BoundaryCount,br,bv,bw,bs] using hh

end CurvedJ3.CellLedger
