import RegularJordan.ActualCapRim
import RegularJordan.ActualCapSideRange

/-! The actual distinguished point and the actual residual rim arc are
inverse identifiers, before passing to the component-color quotient. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

def vertexToGap (full : (⋃ z : Port d b, fullClosed z)=rim d b) :
    Vertex0 d b ≃ Gap0 d b where
  toFun := vertexGap full
  invFun g := ⟨vertexOf full g,(vertex_spec full g).2⟩
  left_inv x := Subtype.ext ((unique_refined full (vertexGap full x)).unique
    (vertex_spec full _) ⟨(vertex_one_gap full x).choose_spec.1,x.2⟩)
  right_inv g := (vertex_one_gap full ⟨vertexOf full g,(vertex_spec full g).2⟩).unique
    (vertex_one_gap full _).choose_spec.1 (vertex_spec full g).1

theorem vertexGap_adjacent (full : (⋃ z : Port d b, fullClosed z)=rim d b) (w : WingIndex d b) :
    vertexGap full ⟨center w,center_refined w⟩=adjacent w :=
  (vertex_one_gap full _).unique (vertex_one_gap full _).choose_spec.1
    ((adjacent_ends full w).2.1 (center_mem w))

theorem vertexToGap_center (full : (⋃ z : Port d b, fullClosed z)=rim d b) (w : WingIndex d b) :
    vertexToGap full ⟨center w,center_refined w⟩=adjacent w := vertexGap_adjacent full w

/-- At either genuine vertex a physical port on that original side is the
first/last *ordered* cell, not just an interval of equal length. -/
theorem cell_at_source {p q : Plane} (c : SideChain d b p q) (ne : p≠q) (j : Fin c.n) :
    p∈fullClosed (c.port j) ↔ j.val=0 := by
  rw [← cell_image]
  constructor
  · rintro ⟨t,ht,e⟩
    have ht0 : t=0 := AffineMap.lineMap_injective ℝ ne (e.trans (AffineMap.lineMap_apply_zero p q).symm)
    have l : c.t j.castSucc ≤ c.t 0 := ht.1.trans_eq (ht0.trans c.zero.symm)
    have h := c.t.le_iff_le.mp l
    exact Nat.eq_zero_of_le_zero h
  · intro at0
    have eq : j.castSucc=0 := Fin.ext at0
    exact ⟨0,⟨by rw [eq,c.zero],c.zero ▸ c.t.monotone (Fin.zero_le j.succ)⟩,AffineMap.lineMap_apply_zero p q⟩

theorem cell_at_target {p q : Plane} (c : SideChain d b p q) (ne : p≠q) (j : Fin c.n) :
    q∈fullClosed (c.port j) ↔ j.val+1=c.n := by
  rw [← cell_image]
  constructor
  · rintro ⟨t,ht,e⟩
    have ht1 : t=1 := AffineMap.lineMap_injective ℝ ne (e.trans (AffineMap.lineMap_apply_one p q).symm)
    have l : c.t (Fin.last c.n) ≤ c.t j.succ := (c.one.trans ht1.symm).le.trans ht.2
    have h := c.t.le_iff_le.mp l
    exact le_antisymm j.isLt h
  · intro at1
    have eq : j.succ=Fin.last c.n := Fin.ext at1
    exact ⟨1,⟨c.one ▸ c.t.monotone (Fin.le_last j.castSucc),by rw [eq,c.one]⟩,AffineMap.lineMap_apply_one p q⟩

/-- The two *physical* endpoint coordinates in the strict parameter order
of a true original side, with precisely the possible reversal. -/
theorem cell_endpoint_order {p q : Plane} (c : SideChain d b p q) (ne : p≠q) (j : Fin c.n) :
    let z:=c.port j
    let l:=AffineMap.lineMap p q (c.t j.castSucc)
    let r:=AffineMap.lineMap p q (c.t j.succ)
    (head z=l ∧ foot z=r) ∨ (foot z=l ∧ head z=r) := by
  intro z l r
  let u : Vertex0 d b := ⟨l,((c.cuts _).mp ⟨j.castSucc,rfl⟩).2⟩
  let v : Vertex0 d b := ⟨r,((c.cuts _).mp ⟨j.succ,rfl⟩).2⟩
  have lr : l≠r := (AffineMap.lineMap_injective ℝ ne).ne (c.t.strictMono
    (show j.castSucc<j.succ from Fin.castSucc_lt_succ)).ne
  have hu : u.1∈fullClosed z := (c.intervals j).ge (left_mem_segment ℝ l r)
  have hv : v.1∈fullClosed z := (c.intervals j).ge (right_mem_segment ℝ l r)
  have ul : l=head z ∨ l=foot z := ((at_end z).mp hu).imp (congrArg Subtype.val) (congrArg Subtype.val)
  have vr : r=head z ∨ r=foot z := ((at_end z).mp hv).imp (congrArg Subtype.val) (congrArg Subtype.val)
  rcases ul with ul|ul <;> rcases vr with vr|vr
  · exact (lr (ul.trans vr.symm)).elim
  · exact Or.inl ⟨ul.symm,vr.symm⟩
  · exact Or.inr ⟨ul.symm,vr.symm⟩
  · exact (lr (ul.trans vr.symm)).elim

theorem cell_vector {p q : Plane} (c : SideChain d b p q) (j : Fin c.n) :
    0<c.t j.succ-c.t j.castSucc ∧
    AffineMap.lineMap p q (c.t j.succ)-AffineMap.lineMap p q (c.t j.castSucc)=
      (c.t j.succ-c.t j.castSucc) • (q-p) := by
  refine ⟨sub_pos.mpr (c.t.strictMono (show j.castSucc<j.succ from Fin.castSucc_lt_succ)),?_⟩
  simp only [AffineMap.lineMap_apply_module',sub_smul]
  abel

#print axioms cell_endpoint_order
#print axioms cell_vector

/-- Both integer cross-counters count the exact same physical bands, once
each. In the arm ledger the convention for the names of the two caps is
opposite, but disagreement of their tags is unchanged. -/
theorem crossNumber_bandList (C : Complete d) (A : ∀ k, Layout d k) :
    CurvedJ3.PairedCaps.crossNumber (pairs C A)=
      (bandList d).countP (fun B => CapPort.tag (B,false)!=CapPort.tag (B,true)) := by
  change CurvedJ3.PairedCaps.crossNumber ((bandList d).map (readingPair C A))=_
  generalize bandList d=l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change (if (!CapPort.tag (x,false)) = (!CapPort.tag (x,true)) then 0 else 1)+
      CurvedJ3.PairedCaps.crossNumber (xs.map (readingPair C A))=_
    rw [ih,List.countP_cons]
    cases CapPort.tag (x,false) <;> cases CapPort.tag (x,true) <;> simp +arith

#print axioms crossNumber_bandList
#print axioms cell_at_source
#print axioms cell_at_target
#print axioms vertexToGap
#print axioms vertexToGap_center
end RegularJordan.ActualSlots.Cap


/-! The complete two-element star of incident cap ports at an original
corner is the preceding side's last physical cell and the next side's
first physical cell. This is a *local* identification and does not assume
an orientation, or even a numbering, for the other cap. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

def startCell {p q : Plane} (c : SideChain d b p q) : Fin c.n := ⟨0,c.positive⟩
def endCell {p q : Plane} (c : SideChain d b p q) : Fin c.n := ⟨c.n-1,by have := c.positive; omega⟩

theorem genuine_corner_star (full : (⋃ z : Port d b,fullClosed z)=rim d b) {p q r : Plane}
    (pq : p≠q) (qr : q≠r) (left : SideChain d b p q) (right : SideChain d b q r)
    (apart : (segment ℝ p q ∩ segment ℝ q r).Subsingleton) :
    let v:=left.port (endCell left)
    let w:=right.port (startCell right)
    v≠w ∧ ∀ z : Port d b,q∈fullClosed z ↔ z=v ∨ z=w := by
  intro v w
  have lv : fullClosed v⊆segment ℝ p q := (side_ports_exact left v).mp ⟨_,rfl⟩
  have rw' : fullClosed w⊆segment ℝ q r := (side_ports_exact right w).mp ⟨_,rfl⟩
  have ne : v≠w := by
    intro eq
    have rv : fullClosed v⊆segment ℝ q r := by rw [eq]; exact rw'
    exact proper v (apart ⟨lv (full_arc v).left_mem,rv (full_arc v).left_mem⟩
      ⟨lv (full_arc v).right_mem,rv (full_arc v).right_mem⟩)
  have ends : (endCell left).val+1=left.n := by change left.n-1+1=left.n; have := left.positive; omega
  have hv : q∈fullClosed v := (cell_at_target left pq _).mpr ends
  have hw : q∈fullClosed w := (cell_at_source right qr _).mpr rfl
  have hq := ((left.cuts _).mp ⟨Fin.last left.n,rfl⟩).2
  rw [left.one,AffineMap.lineMap_apply_one] at hq
  obtain ⟨u,t,_,all⟩ := true_degree_two full hq
  refine ⟨ne,?_⟩
  intro z
  constructor
  · intro member
    have h₁ := (all v).mp hv
    have h₂ := (all w).mp hw
    have h₃ := (all z).mp member
    grind only
  · rintro (rfl|rfl)
    · exact hv
    · exact hw

/-- A refined point strictly inside an original side has a unique cut
index; its complete physical port star is precisely the preceding and
following cells, in the original side's affine order. -/
theorem genuine_flat_star (full : (⋃ z : Port d b,fullClosed z)=rim d b) {p q x : Plane}
    (c : SideChain d b p q) (ne : p≠q) (hx : x∈segment ℝ p q) (marked : x∈refined d b)
    (np : x≠p) (nq : x≠q) :
    ∃ k : Fin (c.n+1), ∃ before after : Fin c.n,
      before.succ=k ∧ after.castSucc=k ∧
      (∀ t : Fin (c.n+1),AffineMap.lineMap p q (c.t t)=x ↔ t=k) ∧
      c.port before≠c.port after ∧ ∀ z : Port d b,x∈fullClosed z ↔ z=c.port before ∨ z=c.port after := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨s,hs,ex⟩ := hx
  obtain ⟨k,hk⟩ := (c.cuts _).mpr ⟨hs,by rw [ex]; exact marked⟩
  have xk : AffineMap.lineMap p q (c.t k)=x :=
    (congrArg (AffineMap.lineMap p q) hk).trans ex
  have nz : k.val≠0 := by
    intro h
    have eq : k=0 := Fin.ext h
    apply np
    rw [←xk,eq,c.zero,AffineMap.lineMap_apply_zero]
  have nl : k.val≠c.n := by
    intro h
    have eq : k=Fin.last c.n := Fin.ext h
    apply nq
    rw [←xk,eq,c.one,AffineMap.lineMap_apply_one]
  have lt := k.isLt
  let i : Fin c.n := ⟨k.val-1,by omega⟩
  let j : Fin c.n := ⟨k.val,by omega⟩
  have ik : i.succ=k := Fin.ext (by change k.val-1+1=k.val; omega)
  have jk : j.castSucc=k := Fin.ext rfl
  have diff : i≠j := by
    intro e
    have h := congrArg Fin.val e
    change k.val-1=k.val at h
    omega
  have unique (t : Fin (c.n+1)) : AffineMap.lineMap p q (c.t t)=x ↔ t=k := by
    rw [←xk]
    exact (AffineMap.lineMap_injective ℝ ne).eq_iff.trans c.t.injective.eq_iff
  have other : c.port i≠c.port j := (chain_unique_ports c ne).ne diff
  have left : x∈fullClosed (c.port i) := by
    rw [c.intervals,ik,xk]
    exact right_mem_segment _ _ _
  have right : x∈fullClosed (c.port j) := by
    rw [c.intervals,jk,xk]
    exact left_mem_segment _ _ _
  obtain ⟨u,v,_,all⟩ := true_degree_two full marked
  refine ⟨k,i,j,ik,jk,unique,other,?_⟩
  intro z
  constructor
  · intro member
    have h₁ := (all (c.port i)).mp left
    have h₂ := (all (c.port j)).mp right
    have h₃ := (all z).mp member
    grind only
  · rintro (rfl|rfl)
    · exact left
    · exact right

#print axioms genuine_flat_star
#print axioms genuine_corner_star
end RegularJordan.ActualSlots.Cap
