import RegularJordan.ActualCapCircle
import audit.PhysicalRows

/-! A dihedral reading of the tagged physical cap is literally a numbering
of the same vertices and ports by the positions of that very word. The
integer order at a flat vertex is related to the real side containing
both numbered ports, including under orientation reversal. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open CurvedJ3.AuditNamedCaps CurvedJ3.AuditGap CurvedJ3.AuditRim
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

theorem word_pointed {x : Vertex0 d b} (A : PointedLayout d b x) [NeZero A.ports.length]
    (f : Vertex0 d b→ℕ) : (circleOfPointed A).word f=A.vertices.map f := by
  apply List.ext_getElem
  · simp only [PhysicalCircle.word,List.length_ofFn,List.length_map]
    exact ports_length A
  · intro i hi hj
    simp only [PhysicalCircle.word,List.getElem_ofFn,List.getElem_map]
    rfl

structure RealReading (d : System D) (b : Bool) (a : List ℕ) (f : Vertex0 d b→ℕ) where
  positive : 0<a.length
  sites : Fin a.length ≃ Vertex0 d b
  ports : Fin a.length ≃ Port d b
  flags : ∀ i, edgeKey (ports i)=Sym2.mk (sites i) (sites ⟨(i.val+1)%a.length,Nat.mod_lt _ positive⟩)
  digits : ∀ i, a.get i=f (sites i)

theorem reading_of_word {n : ℕ} [NeZero n] (Q : PhysicalCircle n (edgeKey (d:=d) (b:=b)))
    (f : Vertex0 d b→ℕ) {a : List ℕ} (eq : Q.word f=a) : Nonempty (RealReading d b a f) := by
  have len : n=a.length := by simpa only [PhysicalCircle.word,List.length_ofFn] using congrArg List.length eq
  subst n
  refine ⟨⟨Nat.pos_of_ne_zero (NeZero.ne _),Q.sites,Q.ports,Q.flags,?_⟩⟩
  intro i
  have z := congrArg (fun l : List ℕ => l[i.val]?) eq
  change (Q.word f)[i.val]?=a[i.val]? at z
  rw [List.getElem?_eq_getElem (by simpa only [PhysicalCircle.word,List.length_ofFn] using i.isLt),
    List.getElem?_eq_getElem i.isLt] at z
  simp only [PhysicalCircle.word,List.getElem_ofFn,Option.some.injEq] at z
  exact z.symm

theorem reading_from_pointed {x : Vertex0 d b} (A : PointedLayout d b x) (f : Vertex0 d b→ℕ)
    {a : List ℕ} (h : a∈readings (A.vertices.map f)) : Nonempty (RealReading d b a f) := by
  letI : NeZero A.ports.length := ⟨(ports_positive A).ne'⟩
  obtain ⟨r,k,eq⟩ := explicit_reading h
  apply reading_of_word ((circleOfPointed A).read r k) f
  rw [PhysicalCircle.read_word,word_pointed,eq]

def realCode (names : List (Color d)) (C : Complete d) (marks : Bool→Finset Plane) (b : Bool)
    (x : Vertex0 d b) : ℕ := encode names (siteLabel C marks b x)

theorem reading_tagged (C : Complete d) (x : ∀ b, Vertex0 d b) (A : ∀ b, PointedLayout d b (x b))
    (m : Bool→Finset Plane) (names : List (Color d)) {a : List ℕ}
    (h : a∈readings ((tagged C (fun t => (A t).toLayout) m b).map (encode names))) :
    Nonempty (RealReading d b a (realCode names C m b)) := by
  apply reading_from_pointed (A b) (realCode names C m b)
  rw [tagged, List.map_map] at h
  exact h

theorem code_parity (names : List (Color d)) (C : Complete d) (m : Bool→Finset Plane) (x : Vertex0 d b) :
    realCode names C m b x%2=(decide (x.1∈m b)).toNat := by
  unfold realCode CurvedJ3.AuditNamedCaps.encode siteLabel
  dsimp only
  cases decide (x.1 ∈ m b) <;> simp [Nat.add_mod]

theorem true_digit (names : List (Color d)) (C : Complete d) (m : Bool→Finset Plane)
    {a : List ℕ} (Q : RealReading d b a (realCode names C m b)) (i : Fin a.length) :
    CurvedJ3.GapLongIndex.tip a i.val=decide ((Q.sites i).1∈m b) := by
  have hi : CurvedJ3.GapLongIndex.digit a i.val=a.get i := by
    simp only [CurvedJ3.GapLongIndex.digit,List.getElem?_eq_getElem i.isLt,Option.getD_some,List.get_eq_getElem]
  rw [CurvedJ3.GapLongIndex.tip,hi,Q.digits,code_parity]
  cases (decide ((Q.sites i).1∈m b)) <;> rfl

theorem reading_flag_mem {a : List ℕ} {f : Vertex0 d b→ℕ} (Q : RealReading d b a f) (i : Fin a.length) :
    (Q.sites i).1∈fullClosed (Q.ports i) ∧
      (Q.sites ⟨(i.val+1)%a.length,Nat.mod_lt _ Q.positive⟩).1∈fullClosed (Q.ports i) := by
  have eq := Q.flags i
  have mem (y : Vertex0 d b) (hy : y∈edgeKey (Q.ports i)) : y.1∈fullClosed (Q.ports i) :=
    (at_end _).mpr (Sym2.mem_iff.mp hy)
  constructor
  · apply mem; rw [eq]; exact Sym2.mem_iff.mpr (Or.inl rfl)
  · apply mem; rw [eq]; exact Sym2.mem_iff.mpr (Or.inr rfl)

theorem flat_from_geometry {I : Type*} (names : List (Color d)) (C : Complete d) (m : Bool→Finset Plane)
    {a : List ℕ} (Q : RealReading d b a (realCode names C m b)) (side : Port d b→I)
    (share : ∀ v w : Port d b, ∀ z : Vertex0 d b, z.1∈fullClosed v → z.1∈fullClosed w →
      z.1∉m b → side v=side w) (i : ℕ) (hi : i+1<a.length)
    (h : CurvedJ3.GapLongIndex.tip a (i+1)=false) :
    side (Q.ports ⟨i+1,hi⟩)=side (Q.ports ⟨i,by omega⟩) := by
  let u : Fin a.length := ⟨i,by omega⟩
  let v : Fin a.length := ⟨i+1,hi⟩
  have eq : (⟨(u.val+1)%a.length,Nat.mod_lt _ Q.positive⟩ : Fin a.length)=v := Fin.ext (Nat.mod_eq_of_lt hi)
  have pv := (reading_flag_mem Q u).2
  rw [eq] at pv
  apply share _ _ (Q.sites v) (reading_flag_mem Q v).1 pv
  have test := true_digit names C m Q v
  change CurvedJ3.GapLongIndex.tip a (i+1)=_ at test
  simpa only [h,false_eq_decide_iff] using test

/-- After re-numbering, the parity counter is the cardinal of the
original tips as literal rim points; refined flat sites have weight zero. -/
theorem number_real_tips (names : List (Color d)) (C : Complete d) (m : Bool→Finset Plane)
    {a : List ℕ} (Q : RealReading d b a (realCode names C m b)) :
    Rows.numberTips a=Nat.card (originalTips m d b) := by
  classical
  let mark (i : Fin a.length) := (Q.sites i).1∈m b
  let S := Finset.univ.filter mark
  have inS (i : Fin a.length) : i∈S ↔ (Q.sites i).1∈m b := by simp [S,mark]
  let e : ↥S ≃ originalTips m d b := {
    toFun := fun i => ⟨Q.sites i.1,(inS _).mp i.2⟩
    invFun := fun x => ⟨Q.sites.symm x.1,(inS _).mpr (by rw [Equiv.apply_symm_apply]; exact x.2)⟩
    left_inv := fun i => Subtype.ext (Q.sites.symm_apply_apply _)
    right_inv := fun x => Subtype.ext (Q.sites.apply_symm_apply _) }
  have mat : a.map (fun n => n%2)=List.ofFn (fun i : Fin a.length => if mark i then 1 else 0) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      let j : Fin a.length := ⟨i,by simpa only [List.length_map] using hi⟩
      simp only [List.getElem_map,List.getElem_ofFn]
      change a.get j%2=if mark j then 1 else 0
      rw [Q.digits,code_parity]
      by_cases h : (Q.sites j).1∈m b <;> simp [mark,h]
  rw [Rows.numberTips,Rows.pref,List.take_length,mat,List.sum_ofFn,Finset.sum_boole,
    ← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  simp [S]

#print axioms number_real_tips
#print axioms reading_from_pointed
#print axioms reading_tagged
#print axioms flat_from_geometry
end RegularJordan.ActualSlots.Cap
