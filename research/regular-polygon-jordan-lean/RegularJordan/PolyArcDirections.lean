import Schoenflies.PrePolygonArc
import RegularJordan.PolyRetainedArc

/-! The two possible directions of a genuine subarc in a *fixed* raw
cyclic realization.  Flat marked vertices are allowed.  Neither an order on
the material slots nor a sign for a subarc is supplied. -/
noncomputable section
open Set Schoenflies
namespace CurvedJ3.PolyReplace.RawDirection

variable {m : ℕ} (P : PrePolygon m)
abbrev I (m : ℕ) := ZMod (m+3)

theorem first_edge (a : I m) {k : ℕ} (hk : 1≤k) : P.edge a⊆P.arc a k := by
  intro x hx
  exact PrePolygon.mem_arc_iff.mpr ⟨0,hk,by simpa using hx⟩

theorem last_edge (a : I m) {k : ℕ} (hk : 1≤k) : P.edge (a+(k:I m)-1)⊆P.arc a k := by
  have he : (((k-1:ℕ):I m))=(k:I m)-1 := by rw [Nat.cast_sub hk,Nat.cast_one]
  intro x hx
  exact PrePolygon.mem_arc_iff.mpr ⟨k-1,by omega,by simpa only [he,add_sub_assoc] using hx⟩

theorem edge_not_pair (a : I m) (p q : Plane) : ¬P.edge a⊆({p,q}:Set Plane) := by
  intro h
  have nv := PrePolygon.vertex_ne_succ (P:=P) a
  have h1 := h (left_mem_segment ℝ (P.vertex a) (P.vertex (a+1)))
  have h2 := h (right_mem_segment ℝ (P.vertex a) (P.vertex (a+1)))
  obtain ⟨x,hx,hxl,hxr⟩ := PrePolygon.exists_mem_segment_ne nv
  rcases pair_eq_of_mem_pair nv h1 h2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (h hx).elim hxl hxr
  · exact (h hx).elim hxr hxl

/-- The two candidate arcs already live in the *same* fixed cyclic list.
Recognize any other Jordan subarc with the same endpoints, without being
given its complementary arc or a proposed cyclic orientation. -/
theorem arc_of_two {A B H : Set Plane} {p q : Plane}
    (hA : IsArcBetween A p q) (hB : IsArcBetween B p q) (hH : IsArcBetween H p q)
    (sub : A⊆B∪H) (meet : B∩H={p,q}) : A=B ∨ A=H := by
  obtain ⟨w,hw⟩ := hA.isConnected_diff.nonempty
  have key (L R : Set Plane) (hl : IsArcBetween L p q) (hr : IsArcBetween R p q)
      (sel : A⊆L∪R) (mt : L∩R={p,q}) (inL : w∈L) : A=L := by
    have inc := avoid_closed_join hl.isArc.isClosed hr.isArc.isClosed hA.isPreconnected_diff
      (sdiff_subset.trans sel) (show Disjoint (A\{p,q}) (L∩R) by
        rw [mt]; exact disjoint_left.mpr fun _ h z => h.2 z) hw inL
    have hsub : A⊆L := (retained_closure_open hA) ▸ closure_minimal inc hl.isArc.isClosed
    exact hA.eq_of_subset_arc hl hl hsub subset_rfl
  rcases sub hw.1 with h|h
  · exact Or.inl (key B H hB hH sub meet h)
  · exact Or.inr (key H B hH hB ((union_comm H B).symm ▸ sub) ((inter_comm H B).trans meet) h)

/-- In the raw orientation, precisely one endpoint of a real subarc
starts its first outgoing elementary edge. The corresponding incoming
edge at the opposite endpoint belongs to the same subarc. -/
theorem one_in_one_out {A : Set Plane} (a b : I m)
    (ha : IsArcBetween A (P.vertex a) (P.vertex b)) (sub : A⊆P.carrier) :
    (P.edge a⊆A ∧ P.edge (b-1)⊆A ∧ ¬P.edge b⊆A ∧ ¬P.edge (a-1)⊆A) ∨
    (P.edge b⊆A ∧ P.edge (a-1)⊆A ∧ ¬P.edge a⊆A ∧ ¬P.edge (b-1)⊆A) := by
  let k := (b-a).val
  have same : a+(k:I m)=b := by dsimp [k]; rw [ZMod.natCast_rightInverse,add_sub_cancel]
  have hk : 1≤k := by
    by_contra! h
    have hk0 : k=0 := by omega
    have hab : a=b := by simpa only [hk0,Nat.cast_zero,add_zero] using same
    obtain ⟨f,_,inj,_,f0,f1⟩ := ha
    exact zero_ne_one (inj (by simp) (by simp) (f0.trans ((congrArg P.vertex hab).trans f1.symm)))
  have less : k≤m+2 := by have := ZMod.val_lt (b-a); dsimp [k]; omega
  have hk' : 1≤m+3-k := by omega
  have less' : m+3-k≤m+2 := by omega
  let B := P.arc a k
  let H := P.arc b (m+3-k)
  have back : b+((m+3-k:ℕ):I m)=a := by
    rw [←same]; exact zmod_add_sub_cancel (by omega) a
  have hb : IsArcBetween B (P.vertex a) (P.vertex b) := by
    simpa only [B,same] using P.isArcBetween_arc a hk less
  have hh : IsArcBetween H (P.vertex a) (P.vertex b) := by
    simpa only [H,back] using (P.isArcBetween_arc b hk' less').reverse
  have cv : B∪H=P.carrier := by
    simpa only [B,H,same] using P.arc_union a (show k≤m+3 by omega)
  have mt : B∩H={P.vertex a,P.vertex b} := by
    simpa only [B,H,same] using P.arc_inter a hk less
  have fa : P.edge a⊆B := first_edge P a hk
  have fb : P.edge b⊆H := first_edge P b hk'
  have lb : P.edge (b-1)⊆B := by simpa only [same] using last_edge P a hk
  have la : P.edge (a-1)⊆H := by simpa only [back] using last_edge P b hk'
  have no (i : I m) (h : P.edge i⊆B) (h' : P.edge i⊆H) : False :=
    edge_not_pair P i _ _ (mt ▸ subset_inter h h')
  rcases arc_of_two ha hb hh (sub.trans cv.ge) mt with rfl|rfl
  · exact Or.inl ⟨fa,lb,fun e => no _ e fb,fun e => no _ e la⟩
  · exact Or.inr ⟨fb,la,fun e => no _ fa e,fun e => no _ lb e⟩

theorem outgoing_xor {A : Set Plane} (a b : I m)
    (ha : IsArcBetween A (P.vertex a) (P.vertex b)) (sub : A⊆P.carrier) :
    (P.edge a⊆A) ↔ ¬P.edge b⊆A := by
  rcases one_in_one_out P a b ha sub with h|h
  · exact ⟨fun _ => h.2.2.1,fun _ => h.1⟩
  · exact ⟨fun q => (h.2.2.1 q).elim,fun q => (q h.1).elim⟩

/-- Nested genuine arcs with a common endpoint have the same raw direction there. -/
theorem nested_xor {A B : Set Plane} (a b c : I m)
    (ha : IsArcBetween A (P.vertex a) (P.vertex b))
    (hb : IsArcBetween B (P.vertex a) (P.vertex c))
    (inc : A⊆B) (sub : B⊆P.carrier) : (P.edge a⊆A) ↔ P.edge a⊆B := by
  refine ⟨fun t => t.trans inc,?_⟩
  intro t
  rcases one_in_one_out P a b ha (inc.trans sub) with h|h
  · exact h.1
  · rcases one_in_one_out P a c hb sub with hh|hh
    · exact (hh.2.2.2 (h.2.1.trans inc)).elim
    · exact (hh.2.2.1 t).elim

/-- At the shared tip of two physically different subarcs, exactly one
of their two owners contains the directed raw edge leaving that tip. -/
theorem neighboring_xor {A B : Set Plane} (a b c : I m)
    (hA : IsArcBetween A (P.vertex a) (P.vertex b))
    (hB : IsArcBetween B (P.vertex a) (P.vertex c))
    (sA : A⊆P.carrier) (sB : B⊆P.carrier)
    (meet : A∩B ⊆ {P.vertex a,P.vertex b}) :
    (P.edge a⊆A) ↔ ¬P.edge a⊆B := by
  have no (i : I m) (h : P.edge i⊆A) (h' : P.edge i⊆B) : False :=
    edge_not_pair P i _ _ ((subset_inter h h').trans meet)
  constructor
  · exact no a
  · intro hB'
    rcases one_in_one_out P a b hA sA with h|h
    · exact h.1
    · rcases one_in_one_out P a c hB sB with hh|hh
      · exact (hB' hh.1).elim
      · exact (no (a-1) h.2.1 hh.2.1).elim

end CurvedJ3.PolyReplace.RawDirection
#print axioms CurvedJ3.PolyReplace.RawDirection.one_in_one_out
#print axioms CurvedJ3.PolyReplace.RawDirection.neighboring_xor
