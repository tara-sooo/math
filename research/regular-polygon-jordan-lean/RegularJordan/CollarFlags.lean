import RegularJordan.ActualCapGaps
import RegularJordan.EndpointAngles

/-! The two bijections behind the straight-collar angle sum are derived,
not postulated. There are two ways of reading each true trim occurrence:
a numbered rectangle end, or one of the two shores of an interior cut or
a real cap gap. A start/end reading selecting one of each pair restricts
this single permutation in both ways. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Collar
open CurvedDudeney RegularPolygonJordan Set Function
open scoped Classical Real

def pickSide {J : Type*} (mark : J×Bool→Bool)
    (toggle : ∀ j,mark (j,false)≠mark (j,true)) (v : Bool) :
    {z : J×Bool // mark z=v} ≃ J :=
  Equiv.ofBijective (fun z=>z.val.1) ⟨by
    rintro ⟨⟨i,u⟩,hu⟩ ⟨⟨j,w⟩,hw⟩ eq
    change i=j at eq; subst j
    cases u <;> cases w <;> first
      | rfl
      | exact ((toggle i) (hu.trans hw.symm)).elim
      | exact ((toggle i) (hw.trans hu.symm)).elim,
    by
      intro i
      by_cases h : mark (i,false)=v
      · exact ⟨⟨(i,false),h⟩,rfl⟩
      · have k : mark (i,true)=v := by
          have n := toggle i
          cases e : mark (i,false) <;> cases e' : mark (i,true) <;> cases v <;> simp_all
        exact ⟨⟨(i,true),k⟩,rfl⟩⟩

def restrictSign {A B : Type*} (φ : A ≃ B) (mark : A→Bool) (v : Bool) :
    {a : A // mark a=v} ≃ {b : B // mark (φ.symm b)=v} where
  toFun a := ⟨φ a.val, by simpa using a.property⟩
  invFun b := ⟨φ.symm b.val,b.property⟩
  left_inv a := Subtype.ext (φ.symm_apply_apply _)
  right_inv b := Subtype.ext (φ.apply_symm_apply _)

variable {X Y : Set Plane} {D : Dissection X Y 3} {d : Dynamics.System D}
abbrev Groups (p : Pieces d) (b : Bool) := Rect.Interior p b ⊕ Cap.Gaps p b

def chart (p : Pieces d) (b : Bool) : Rect.Ends p ≃ Groups p b × Bool :=
  ((Rect.component_ends p b).choose.trans (Equiv.sumCongr (Equiv.refl _) (Cap.gapEnds p b))).trans
    (Equiv.sumProdDistrib (Rect.Interior p b) (Cap.Gaps p b) Bool).symm

/-- Given the direction along the intrinsic parameter of each true
middle, at one of its ends the owner is entering the residual drawing;
at the other it is leaving it. Reversal of a material chart is allowed. -/
def enter (along : Dynamics.Visit d → Bool) (p : Pieces d) (z : Rect.Ends p) : Bool :=
  let f := Rect.matching d (Rect.full p z)
  decide (f.2=along f.1)

variable (p : Pieces d) (b : Bool) (mark : Rect.Ends p → Bool)
variable (pairRect : ∀ r, mark (r,false)≠mark (r,true))
variable (pairCut : ∀ k,mark ((chart p b).symm (k,false))≠mark ((chart p b).symm (k,true)))

def atRect (v : Bool) : Groups p b ≃ Rect.Selected p :=
  ((pickSide (fun z=>mark ((chart p b).symm z)) pairCut v).symm.trans
    (restrictSign (chart p b) mark v).symm).trans (pickSide mark pairRect v)

def occ (v : Bool) (k : Groups p b) : Rect.Ends p :=
  let sh := (pickSide (fun z=>mark ((chart p b).symm z)) pairCut v).symm k
  (chart p b).symm sh.val

theorem occ_rect (v : Bool) (k : Groups p b) :
    (occ p b mark pairCut v k).1=atRect p b mark pairRect pairCut v k := rfl

theorem occ_sign (v : Bool) (k : Groups p b) : mark (occ p b mark pairCut v k)=v :=
  ((pickSide (fun z=>mark ((chart p b).symm z)) pairCut v).symm k).property

theorem occ_cut (v : Bool) (k : Groups p b) : ((chart p b) (occ p b mark pairCut v k)).1=k := by
  dsimp only [occ]
  rw [Equiv.apply_symm_apply]
  exact (pickSide (fun z=>mark ((chart p b).symm z)) pairCut v).apply_symm_apply k

#print axioms chart
#print axioms atRect
#print axioms occ_cut
end RegularJordan.ActualSlots.Collar
