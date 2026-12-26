import RegularJordan.ActualCapSideOrder

/-! # Refined gap counts and the physical local charge

A trim mark on a true corner is classified as a corner even if multiple
pieces meet there. The remaining old roots are strictly non-corner.
Added exterior cuts are a disjoint third category; their identification
with the charged singular-path starts is at the exact same tagged point.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

theorem actual_cut (u : Dynamics.State d) :
    encode d u ∈ rQ d ↔ u∈Return.exceptional (Dynamics.F d) (Dynamics.exterior d) (Dynamics.singular d) :=
  Conjugacy.exceptional_iff (encode d) (encode_injective d) (realF_encode d)

theorem cut_location {x : Plane} (h : x∈cutPoints d b) :
    x∈refined d b ∧ x ∉ Physical.sites (d.cuts b) ∧
      x∉(Dynamics.host X Y b).extremePoints ℝ := by
  obtain ⟨u,hb,hp,hq⟩ := h
  have he := ((actual_cut u).mp hq).1
  have hr : x ∈ rim d b := by
    change u.1.2.2 ∈ frontier (Dynamics.host X Y u.1.1) at he
    rwa [hb,hp] at he
  have no : x ∉ Physical.sites (d.cuts b) := by
    intro hx
    apply disjoint_left.mp (terminal_disjoint d) he
    change u.1.2.2 ∈ Physical.sites (d.cuts u.1.1)
    rw [hp,hb]; exact hx
  have nc : x ∉ (Dynamics.host X Y b).extremePoints ℝ := by
    obtain ⟨A,hA,_,atx⟩ := u.2
    have sub : A ⊆ Dynamics.host X Y u.1.1 := hA.2.1.trans
      (frontier_subset_closure.trans (((partition D _).closed _).closure_eq.le.trans ((partition D _).subset_host _)))
    exact hp ▸ hb ▸ Straight.through_not_extreme sub atx
  refine ⟨⟨hr,?_⟩,no,nc⟩
  intro h
  obtain ⟨z,t,ht,et⟩ := mem_iUnion.mp h
  obtain ⟨v,ev,bv,xv,_,_⟩ := CapPort.state z.1 ht
  have eq := CapPort.exterior_injective he (hb.trans (bv.trans z.2).symm) (hp.trans (xv.trans et).symm)
  have eg : CapPort.code z.1 t ∈ good d := by
    obtain ⟨r,_,er⟩ := (CapPort.recAt z.1).2
    exact connectedComponentIn_subset _ _ (er.ge ((CapPort.code_image z.1).le ⟨t,ht,rfl⟩))
  exact eg.2 ((congrArg (encode d) eq).trans ev ▸ hq)

abbrev LocalCut (p : Pieces d) (b : Bool) := {x : Plane // x ∈ cutPoints d b ∧ contains p (b,x)}
abbrev BothCuts (p : Pieces d) :=
  {z : Bool × Plane // z.2 ∈ cutPoints d z.1 ∧ contains p z}

def realCut (p : Pieces d) (z : Cuts p) : BothCuts p := by
  let u := z.1.val
  exact ⟨(u.1.1,u.1.2.2),⟨u,rfl,rfl,(actual_cut u).mpr z.1.2⟩,z.2⟩

theorem realCut_bijective (p : Pieces d) : Bijective (realCut p) := by
  constructor
  · intro z w he
    have e := congrArg Subtype.val he
    have hb : z.1.val.1.1 = w.1.val.1.1 := congrArg (fun q : Bool × Plane => q.1) e
    have hx : z.1.val.1.2.2 = w.1.val.1.2.2 := congrArg (fun q : Bool × Plane => q.2) e
    exact Subtype.ext (Subtype.ext (CapPort.exterior_injective z.1.2.1 hb hx))
  · rintro ⟨⟨k,x⟩,⟨u,hb,hx,hq⟩,hp⟩
    have hpt : (u.1.1,u.1.2.2) = (k,x) := Prod.ext hb hx
    exact ⟨⟨⟨u,(actual_cut u).mp hq⟩,hpt ▸ hp⟩,Subtype.ext hpt⟩

def localCut_levels (p : Pieces d) : BothCuts p ≃ LocalCut p false ⊕ LocalCut p true where
  toFun z := by
    obtain ⟨⟨k,x⟩,hx⟩ := z
    cases k
    · exact .inl ⟨x,hx⟩
    · exact .inr ⟨x,hx⟩
  invFun
    | .inl z => ⟨(false,z.1),z.2⟩
    | .inr z => ⟨(true,z.1),z.2⟩
  left_inv := by rintro ⟨⟨k,x⟩,hx⟩; cases k <;> rfl
  right_inv := by rintro (⟨x,hx⟩|⟨x,hx⟩) <;> rfl

instance finiteLocalCut (p : Pieces d) (b : Bool) : Finite (LocalCut p b) := by
  letI := (cuts_finite d b).fintype
  exact Finite.of_injective (fun x : LocalCut p b => (⟨x.1,x.2.1⟩ : cutPoints d b))
    (fun _ _ h => Subtype.ext (congrArg (fun a : ↥(cutPoints d b) => a.1) h))

theorem local_added_bound (p : Pieces d) :
    Nat.card (LocalCut p false) + Nat.card (LocalCut p true) ≤ Nat.card (Triple p false) + Nat.card (Triple p true) := by
  have e := (Equiv.ofBijective _ (realCut_bijective p)).trans (localCut_levels p)
  have bound := local_charge_bound p
  rw [Nat.card_congr e] at bound
  letI := Fintype.ofFinite (LocalCut p false)
  letI := Fintype.ofFinite (LocalCut p true)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_sum] using bound

abbrev TrueTip (m : Bool → Finset Plane) (p : Pieces d) (b : Bool) :=
  {x : Vertices p b // x.val ∈ m b}
abbrev OpenRoot (m : Bool → Finset Plane) (p : Pieces d) (b : Bool) :=
  {x : Vertices p b // x.val ∉ m b ∧ x.val ∈ Physical.rimSites (d.cuts b)}

def classify {m : Bool → Finset Plane} (hm : Retains d m) (sides : Sides d m b)
    (extreme : ∀ x ∈ m b, x ∈ (Dynamics.host X Y b).extremePoints ℝ) (p : Pieces d)
    (x : Vertices p b) : TrueTip m p b ⊕ (OpenRoot m p b ⊕ LocalCut p b) := by
  by_cases h : x.val ∈ m b
  · exact .inl ⟨x,h⟩
  by_cases r : x.val ∈ Physical.rimSites (d.cuts b)
  · exact .inr (.inl ⟨x,h,r⟩)
  exact .inr (.inr ⟨x.val,((refined_iff hm sides extreme x.2.1.1).mp x.2.1).elim
    (fun q => (r q).elim) (fun q => q.resolve_left h),x.2.2⟩)

def forgetLabel {m : Bool → Finset Plane} (p : Pieces d) (b : Bool) :
    TrueTip m p b ⊕ (OpenRoot m p b ⊕ LocalCut p b) → Vertices p b
  | .inl z => z.1
  | .inr (.inl z) => z.1
  | .inr (.inr z) => ⟨z.1,(cut_location z.2.1).1,z.2.2⟩

def tipRootCut {m : Bool → Finset Plane} (hm : Retains d m) (sides : Sides d m b)
    (extreme : ∀ x ∈ m b, x ∈ (Dynamics.host X Y b).extremePoints ℝ) (p : Pieces d) :
    Vertices p b ≃ (TrueTip m p b ⊕ (OpenRoot m p b ⊕ LocalCut p b)) where
  toFun := classify hm sides extreme p
  invFun := forgetLabel p b
  left_inv x := by
    unfold classify
    split
    · rfl
    · split <;> rfl
  right_inv := by
    rintro (⟨x,h⟩|⟨x,hn,hr⟩|⟨x,hq,hp⟩)
    · simp [classify,forgetLabel,h]
    · simp [classify,forgetLabel,hn,hr]
    · have notM : x∉m b := fun h => (cut_location hq).2.2 (extreme x h)
      have notR : x∉Physical.rimSites (d.cuts b) := fun h => (cut_location hq).2.1 (Finset.mem_union_left _ h)
      simp [classify,forgetLabel,notM,notR]

#print axioms realCut_bijective
#print axioms local_added_bound
#print axioms tipRootCut
end RegularJordan.ActualSlots.Cap
