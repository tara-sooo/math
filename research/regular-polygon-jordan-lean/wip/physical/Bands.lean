import CurvedJ3.RecordEnds

/-! # Actual finite exterior bands, counted once
Every regular component determines one other whole component. This is a
fixed-point-free involution of a finite type; an intrinsic band may thus
be represented by the endpoint with the smaller finite index without any
geometric orientation convention. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set Function CurvedDudeney Reversal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

def Paired (d : System D) (A B : Record d) : Prop :=
  ∃ n : ℕ, ∃ g : ℝ ≃ᵢ ℝ, (∀ x ∈ A.1, First (realF d) (rE d) (rB d) n x (g x)) ∧ g '' A.1 = B.1

theorem Paired.unique {d : System D} {A B B' : Record d} (h : Paired d A B) (h' : Paired d A B') :
    B = B' := by
  obtain ⟨n,g,hh,hg⟩ := h
  obtain ⟨m,f,hf,hf'⟩ := h'
  have eqs : EqOn g f A.1 := fun z hz => (Return.first_unique (hh z hz) (hf z hz)).2
  exact Subtype.ext (hg.symm.trans (eqs.image_eq.trans hf'))

theorem Paired.reverse {d : System D} {A B : Record d} (h : Paired d A B) : Paired d B A := by
  obtain ⟨n,g,hh,hg⟩ := h
  have hC : Involutive (realC d) :=
    Conjugacy.lift_involutive _ (encode_injective d) (congruence_involutive d)
  have hI : Involutive (realI d) :=
    Conjugacy.lift_involutive _ (encode_injective d) (seam_involutive d)
  have hE (t : ℝ) (ht : t ∈ rE d) : realI d t = t := by
    obtain ⟨v,hv,rfl⟩ := ht
    rw [realI,Conjugacy.lift_at _ (encode_injective d),(fixed_iff_terminal d _).mpr (Or.inl hv)]
  have hB (t : ℝ) (ht : t ∈ rB d) : realI d t = t := by
    obtain ⟨v,hv,rfl⟩ := ht
    rw [realI,Conjugacy.lift_at _ (encode_injective d),(fixed_iff_terminal d _).mpr (Or.inr hv)]
  refine ⟨n,g.symm,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hg.ge hy
    simpa only [g.symm_apply_apply] using (hh x hx).reverse hC hI hE hB
  · ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,hx,rfl⟩ := hg.ge hy
      simpa only [g.symm_apply_apply] using hx
    · intro hz
      exact ⟨g z,hg.le ⟨z,hz,rfl⟩,g.symm_apply_apply z⟩

theorem partner_exists (d : System D) (A : Record d) : ∃ B : Record d, Paired d A B ∧ A≠B := by
  obtain ⟨x,hx,hA⟩ := A.2
  obtain ⟨n,g,hfirst,himage,hne⟩ := actual_component_pairing d hx
  have gx : g x ∈ good d := connectedComponentIn_nonempty_iff.mp
    ⟨g x,himage.le ⟨x,mem_connectedComponentIn hx,rfl⟩⟩
  let B : Record d := ⟨connectedComponentIn (good d) (g x),⟨g x,gx,rfl⟩⟩
  refine ⟨B,⟨n,g,hA ▸ hfirst,hA ▸ himage⟩,?_⟩
  intro he
  exact hne (hA.trans (congrArg Subtype.val he))

def partner (d : System D) (A : Record d) : Record d := (partner_exists d A).choose
theorem paired_partner (d : System D) (A : Record d) : Paired d A (partner d A) :=
  (partner_exists d A).choose_spec.1
theorem partner_free (d : System D) (A : Record d) : partner d A ≠ A :=
  (partner_exists d A).choose_spec.2.symm
theorem partner_involutive (d : System D) : Involutive (partner d) := fun A =>
  (paired_partner d (partner d A)).unique (paired_partner d A).reverse

noncomputable instance recordFintype (d : System D) : Fintype (Record d) := Fintype.ofFinite _
def orderRecord (d : System D) := Fintype.equivFin (Record d)
def Band (d : System D) := {A : Record d // orderRecord d A < orderRecord d (partner d A)}

instance bandFinite (d : System D) : Finite (Band d) := Finite.of_injective _ Subtype.val_injective

theorem exactly_one_band (d : System D) (A : Record d) :
    ∃! B : Band d, B.1 = A ∨ partner d B.1 = A := by
  let p := partner d
  let e := orderRecord d
  have hp : p (p A)=A := partner_involutive d A
  have hne : e A≠e (p A) := e.injective.ne (partner_free d A).symm
  have uniqueB (B C : Band d) (h : B.1=A ∨ p B.1=A) (h' : C.1=A ∨ p C.1=A) : B=C := by
    apply Subtype.ext
    have hB : e B.1 < e (p B.1) := B.2
    have hC : e C.1 < e (p C.1) := C.2
    rcases h with h|h <;> rcases h' with h'|h'
    · exact h.trans h'.symm
    · have eq := h.trans h'.symm
      have rev : p B.1 = C.1 := (congrArg p eq).trans (partner_involutive d C.1)
      have hbad : e (p C.1) < e C.1 := calc
        e (p C.1) = e B.1 := congrArg e eq.symm
        _ < e (p B.1) := hB
        _ = e C.1 := congrArg e rev
      exact (lt_asymm hC hbad).elim
    · have eq := h'.trans h.symm
      have rev : p C.1 = B.1 := (congrArg p eq).trans (partner_involutive d B.1)
      have hbad : e (p B.1) < e B.1 := calc
        e (p B.1) = e C.1 := congrArg e eq.symm
        _ < e (p C.1) := hC
        _ = e B.1 := congrArg e rev
      exact (lt_asymm hB hbad).elim
    · exact (partner_involutive d).injective (h.trans h'.symm)
  rcases lt_or_gt_of_ne hne with hl | hr
  · exact ⟨⟨A,hl⟩,Or.inl rfl,fun C hC => uniqueB _ _ hC (Or.inl rfl)⟩
  · let B : Band d := ⟨p A,show e (p A) < e (p (p A)) from hp ▸ hr⟩
    exact ⟨B,Or.inr hp,fun C hC => uniqueB _ _ hC (Or.inr hp)⟩

#print axioms partner_involutive
#print axioms exactly_one_band
end RegularPolygonJordan.Dynamics
