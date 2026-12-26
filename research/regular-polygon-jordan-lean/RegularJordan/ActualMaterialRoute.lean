import RegularJordan.ActualWings
import RegularJordan.ActualCharge

/-! The true (untrimmed) left or right side of each band is a legal
path through the same numbered residual slots as its trimmed side.
No continuation map is applied to a singular endpoint. Every step
uses continuity of the actual isometry on the *closed* record. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.MaterialRoute
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function Relation MaterialWing
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

def number (v : Visit d) (e : Bool) := (Rect.matching d).symm (v,e)

theorem number_key (v : Visit d) (e : Bool) : Flags.key (v,e)=Rect.key (number v e) := by
  let a := number v e
  have he : Rect.matching d a=(v,e) := (Rect.matching d).apply_symm_apply _
  exact (congrArg Flags.key he).symm.trans ((Rect.actual a).choose_spec)

theorem true_closed (B : Band d) (e : Bool) : wholeTime B e∈closure B.1.1 := by
  obtain ⟨hl,hm,hr,eq⟩ := bounds B
  rw [eq,closure_Ioo (hl.trans (hm.trans hr)).ne]
  cases e
  · exact left_mem_Icc.mpr (hl.trans (hm.trans hr)).le
  · exact right_mem_Icc.mpr (hl.trans (hm.trans hr)).le

def atVisit (v : Visit d) (e : Bool) : ActualSlots.State d :=
  ⟨v.tag,(number v e).1.val,v.coord (wholeTime v.1 e),on_named (number_key v e) (trim_and_true v e).2⟩

theorem own (v : Visit d) (e : Bool) : label d (atVisit v e).slot = v.owner :=
  (congrArg Prod.fst (number_key v e)).symm

theorem start_pos (v : Visit d) (e : Bool) :
    position d (atVisit v e) = v.1.route.point v.2.castSucc (wholeTime v.1 e) := by
  let y := v.1.route.point v.2.castSucc (wholeTime v.1 e)
  change (if v.tag then D.motion (label d (atVisit v e).slot) else IsometryEquiv.refl Plane)
    (pull D v.tag v.owner y)=y
  rw [own]
  cases h : v.tag
  · rfl
  · exact (D.motion v.owner).apply_symm_apply y

theorem tag_next (B : Band d) (j : Fin B.route.time) :
    (B.route.chart j.succ).1.1 = !(B.route.chart j.castSucc).1.1 := by
  let t := B.lo
  have ht : t∈B.1.1 := B.trim.2 (left_mem_Icc.mpr B.trim.1.le)
  obtain ⟨u,eu,_,hu,_,_⟩ := B.route.lifting j.castSucc ht
  obtain ⟨v,ev,_,hv,_,_⟩ := B.route.lifting j.succ ht
  have step : F d u=v := by
    apply encode_injective d
    rw [← realF_encode,eu,ev]
    exact (iterate_succ_apply' (realF d) j.val t).symm
  have sw (w : Dynamics.State d) : (F d w).1.1 = !w.1.1 := by
    obtain ⟨⟨b,i,x⟩,h⟩ := w
    cases b <;> rfl
  exact hv.symm.trans ((step ▸ sw u).trans (congrArg Bool.not hu))

theorem end_site (v : Visit d) (e : Bool) : site (flip (atVisit v e)) =
    ((v.1.route.chart v.2.succ).1.1,v.1.route.point v.2.succ (wholeTime v.1 e)) := by
  apply Prod.ext (tag_next v.1 v.2).symm
  change position d (flip (atVisit v e)) = _
  rw [flip_position,own,start_pos]
  exact (v.1.route.motion_on_closure v.2 (true_closed v.1 e)).symm

theorem start_site (v : Visit d) (e : Bool) : site (atVisit v e) =
    ((v.1.route.chart v.2.castSucc).1.1,v.1.route.point v.2.castSucc (wholeTime v.1 e)) :=
  Prod.ext rfl (start_pos v e)

theorem next_site (B : Band d) (e : Bool) (j k : Fin B.route.time) (h : j.val+1=k.val) :
    site (flip (atVisit (⟨B,j⟩ : Visit d) e))=site (atVisit (⟨B,k⟩ : Visit d) e) := by
  rw [end_site,start_site]
  have H : j.succ=k.castSucc := Fin.ext h
  exact congrArg (fun t => ((B.route.chart t).1.1,B.route.point t (wholeTime B e))) H

/-- The exterior coordinates at the two ends of a full band really are
linked by physical moves of the given Jordan dissection. -/
theorem full_path (B : Band d) (e : Bool) :
    ∃ u v : ActualSlots.State d, site u =
        ((B.route.chart 0).1.1,B.route.point 0 (wholeTime B e)) ∧
      site v = ((B.route.chart (Fin.last B.route.time)).1.1,
        B.route.point (Fin.last B.route.time) (wholeTime B e)) ∧
      ReflTransGen (Move d) u v := by
  let start : Fin B.route.time := ⟨0,B.route.positive⟩
  let stop : Fin B.route.time := ⟨B.route.time-1,by have := B.route.positive; omega⟩
  let u := atVisit (⟨B,start⟩ : Visit d) e
  have go (k : ℕ) (hk : k<B.route.time) : ReflTransGen (Move d) u
      (flip (atVisit (⟨B,⟨k,hk⟩⟩ : Visit d) e)) := by
    induction k with
    | zero => exact .single (flip_move u)
    | succ k ih =>
      have k0 : k<B.route.time := by omega
      have eq := next_site B e ⟨k,k0⟩ ⟨k+1,hk⟩ rfl
      exact ((ih k0).tail (SlotMotion.Move.contact (congrArg Prod.fst eq) (congrArg Prod.snd eq))).tail
        (flip_move _)
  refine ⟨u,flip (atVisit (⟨B,stop⟩ : Visit d) e),start_site _ _,?_,go _ stop.isLt⟩
  rw [end_site]
  have hh : stop.succ=Fin.last B.route.time := by
    apply Fin.ext
    change B.route.time-1+1=B.route.time
    have := B.route.positive
    omega
  exact congrArg (fun t => ((B.route.chart t).1.1,B.route.point t (wholeTime B e))) hh

#print axioms number_key
#print axioms next_site
#print axioms full_path
end RegularJordan.ActualSlots.MaterialRoute
