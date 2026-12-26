import RegularJordan.ActualRectangles

/-! Extend each real strip in both directions from its trim to the *true*
ends of its full record. The maximal interval is used only at interior
parameters for the itinerary: arbitrary Jordan endpoints need not have
a uniquely continued orbit. Closedness on the material circle suffices to
recover the endpoints, and the entire wing belongs to one numbered slot. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.MaterialWing
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

def a (B : Band d) := sInf B.1.1
def z (B : Band d) := sSup B.1.1

theorem bounds (B : Band d) : a B < B.lo ∧ B.lo < B.hi ∧ B.hi < z B ∧
    B.1.1 = Ioo (a B) (z B) := by
  obtain ⟨_,l,r,lt,eq,_⟩ := record_ends d B.1
  have h := B.trim
  unfold a z
  rw [eq,csInf_Ioo lt,csSup_Ioo lt]
  rw [eq] at h
  exact ⟨(h.2 (left_mem_Icc.mpr h.1.le)).1,h.1,(h.2 (right_mem_Icc.mpr h.1.le)).2,rfl⟩

def lo (B : Band d) (b : Bool) := if b then B.hi else a B
def hi (B : Band d) (b : Bool) := if b then z B else B.lo
def wholeTime (B : Band d) (b : Bool) := if b then z B else a B
def wing (v : Visit d) (b : Bool) := v.coord '' Icc (lo v.1 b) (hi v.1 b)

theorem nondegenerate (B : Band d) (b : Bool) : lo B b < hi B b := by
  cases b
  · exact (bounds B).1
  · exact (bounds B).2.2.1

theorem remains_closed (d : System D) (i : Fin 3) : IsClosed (remaining d i) := by
  rw [← (parts d i).cover]
  exact isClosed_iUnion_of_finite (parts d i).closed

/-- Legal open parameters outside the trim of their own visit do not
meet any removed open middle of this owner. -/
theorem outside_trim (v : Visit d) {t : ℝ} (ht : t ∈ v.1.1.1)
    (off : t ≤ v.1.lo ∨ v.1.hi ≤ t) : v.coord t ∈ remaining d v.owner := by
  refine ⟨v.on_owner ht,?_⟩
  intro removed
  obtain ⟨w,⟨s,hs,eq⟩,ne⟩ := mem_iUnion.mp removed
  change w.1.coord s=v.coord t at eq
  have h := Visit.identify v w.1 ht (w.1.1.trim.2 hs) (Prod.ext w.2.symm eq.symm)
  rw [h.1,h.2] at off
  apply ne
  change v.coord t=w.1.coord w.1.1.lo ∨ v.coord t=w.1.coord w.1.1.hi
  rw [← eq]
  rcases off with lt|rt
  · exact Or.inl (congrArg _ (le_antisymm lt hs.1))
  · exact Or.inr (congrArg _ (le_antisymm hs.2 rt))

/-- Both genuine endpoints survive, by the closed surviving-carrier
union, not by extrapolation of a first-return map at an endpoint. -/
theorem remains (v : Visit d) (b : Bool) : wing v b ⊆ remaining d v.owner := by
  rintro _ ⟨t,ht,rfl⟩
  have hclosed : IsClosed (v.coord ⁻¹' remaining d v.owner) :=
    (remains_closed d v.owner).preimage v.unit_speed.continuous
  have h : Ioo (lo v.1 b) (hi v.1 b) ⊆ v.coord ⁻¹' remaining d v.owner := by
    intro s hs
    obtain ⟨l,m,r,eq⟩ := bounds v.1
    cases b
    · change a v.1 < s ∧ s < v.1.lo at hs
      exact outside_trim v (eq.ge ⟨hs.1,hs.2.trans (m.trans r)⟩) (Or.inl hs.2.le)
    · change v.1.hi < s ∧ s < z v.1 at hs
      exact outside_trim v (eq.ge ⟨(l.trans m).trans hs.1,hs.2⟩) (Or.inr hs.1.le)
  apply (closure_minimal h hclosed)
  rwa [closure_Ioo (nondegenerate v.1 b).ne]

theorem joined (v : Visit d) (b : Bool) : IsConnected (wing v b) :=
  (isConnected_Icc (nondegenerate v.1 b).le).image v.coord v.unit_speed.continuous.continuousOn

theorem one_slot {i : Fin 3} {S : Set Plane} (h : IsConnected S) (sub : S ⊆ remaining d i) :
    ∃! j, S ⊆ (parts d i).part j := by
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨j,hj,huj⟩ := (unique_piece d i x).mp (sub hx)
  let A := (parts d i).part
  let T := ⋃ k : {k : Fin (parts d i).count // k ≠ j}, A k.val
  have hT : IsClosed T := isClosed_iUnion_of_finite (fun k => (parts d i).closed k.val)
  have sep : Disjoint (A j) T := by
    apply disjoint_left.mpr
    rintro y hy hyT
    obtain ⟨k,hk⟩ := mem_iUnion.mp hyT
    exact disjoint_left.mp ((parts d i).apart j k.val k.2.symm) hy hk
  have cov : S ⊆ A j ∪ T := by
    intro y hy
    obtain ⟨k,hk,_⟩ := (unique_piece d i y).mp (sub hy)
    by_cases eq : k=j
    · exact Or.inl (eq ▸ hk)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,eq⟩,hk⟩)
  have alt := isPreconnected_iff_subset_of_disjoint_closed.mp h.isPreconnected
    (A j) T ((parts d i).closed j) hT cov (by rw [sep.inter_eq,inter_empty])
  exact ⟨j,alt.resolve_right (fun hh => disjoint_left.mp sep hj (hh hx)),fun k hk => huj k (hk hx)⟩

theorem wing_slot (v : Visit d) (b : Bool) :
    ∃! j, wing v b ⊆ (parts d v.owner).part j := one_slot (joined v b) (remains v b)

theorem trim_and_true (v : Visit d) (b : Bool) :
    v.coord (Flags.time v.1 b) ∈ wing v b ∧ v.coord (wholeTime v.1 b) ∈ wing v b := by
  obtain ⟨left,_,right,_⟩ := bounds v.1
  cases b
  · exact ⟨⟨_,right_mem_Icc.mpr left.le,rfl⟩,⟨_,left_mem_Icc.mpr left.le,rfl⟩⟩
  · exact ⟨⟨_,left_mem_Icc.mpr right.le,rfl⟩,⟨_,right_mem_Icc.mpr right.le,rfl⟩⟩

/-- Identify the slot of a true, untrimmed endpoint using the original
owner *and* the trim point on the globally matched numbered rectangle. -/
theorem on_named {v : Visit d} {b : Bool} {q : Rect.R d × Bool}
    (eq : Flags.key (v,b) = Rect.key q) : wing v b ⊆ support d q.1.val := by
  obtain ⟨j,hj,_⟩ := wing_slot v b
  obtain ⟨⟨⟨i,k⟩,cut⟩,e⟩ := q
  have own : v.owner=i := congrArg Prod.fst eq
  subst i
  have same : v.coord (Flags.time v.1 b)=Rect.tip (d:=d) (⟨⟨v.owner,k⟩,cut⟩,e) :=
    congrArg Prod.snd eq
  have htip := Rect.tip_mem (d:=d) (⟨⟨v.owner,k⟩,cut⟩,e)
  have hit := hj (trim_and_true v b).1
  rw [same] at hit
  have jk : j=k := by
    by_contra ne
    exact disjoint_left.mp ((parts d v.owner).apart j k ne) hit htip
  exact jk ▸ hj

#print axioms remains
#print axioms wing_slot
#print axioms on_named
end RegularJordan.ActualSlots.MaterialWing
