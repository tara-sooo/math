import RegularJordan.ActualCapAccess

/-! If a real surviving owner slot touches a specified numbered middle,
follow that particular middle's side to its *specified* actual cap tag.
Thus a common slot touching two differently colored (same-cap) bands is
a mixed residual component; no choice of a cap independent of the visit,
no global surface connectedness, and no perimeter measure are needed. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function Relation MiddleSlots
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

def firstTag (v : Visit d) := CapPort.tag (v.1,false)
def firstSite (v : Visit d) (e : Bool) :=
  (firstTag v,CapPort.point (v.1,false) (Flags.time v.1 e))

theorem first_mark (v : Visit d) (e : Bool) : (firstSite v e).2 ∈ marked d (firstTag v) := by
  apply marks_spec.mpr
  let i : Port d (firstTag v) := ⟨(v.1,false),rfl⟩
  cases e
  · exact ⟨i,Or.inl rfl⟩
  · exact ⟨i,Or.inr rfl⟩

theorem visit_site (p : Pieces d) (v : Visit d) (e : Bool) (owner : p.1 = v.owner)
    (atFlag : v.coord (Flags.time v.1 e) ∈ support d p) :
    contains p (firstSite v e) := by
  let t := Flags.time v.1 e
  have ht : t∈v.1.1.1 := Flags.inside _ _
  obtain ⟨x,_,_,ex,_,hv⟩ := v.actual ht
  let u := (F d)^[v.2.val] x
  have key : intrinsic d u = Flags.key (v,e) := hv
  obtain ⟨a,c,ha,hc,path⟩ := follow_survivor x ((iterate_survives x v.2.val).mp (flags_survive u key)) v.2.val
  obtain ⟨x0,e0,b0,p0,_,_⟩ := CapPort.state (v.1,false) ht
  have xeq : x=x0 := encode_injective d (ex.trans ((v.1.route.eval 0 ht).trans e0.symm))
  have hc' : realizes c u := hc
  let w : ActualSlots.State d := ⟨u.1.1,p,v.coord t,atFlag⟩
  have direct : position d w = place D u.1.1 v.owner (v.coord t) := by
    change SlotMotion.mapAt (label d) D.motion u.1.1 p (v.coord t) = _
    cases eq : u.1.1
    · rfl
    · exact congrArg (fun i => D.motion i (v.coord t)) owner
  have po := read_place u
  have hu : intrinsic d u=(v.owner,v.coord t) := hv
  have ho := congrArg Prod.fst hu
  rw [intrinsic_formula] at ho
  rw [show u.1.2.1=v.owner from ho,show (intrinsic d u).2=v.coord t from congrArg Prod.snd hu] at po
  have es : site w=site c := Prod.ext hc'.1.symm ((direct.trans po).trans hc'.2.2.symm)
  have lk : linked p c.slot := extend (a := w) (c := c) .refl es
  have la : linked p a.slot := lk.trans (linked_symm (walk_stays (p := a.slot) .refl path))
  rw [← xeq] at b0 p0
  exact ⟨a,la,Prod.ext (ha.1.trans b0) (ha.2.2.trans p0)⟩

theorem flag_reaches_gap (p : Pieces d) (v : Visit d) (e : Bool) (owner : p.1 = v.owner)
    (atFlag : v.coord (Flags.time v.1 e) ∈ support d p) :
    ∃ g : Gaps p (firstTag v), (firstSite v e).2 ∈ (arc g.1).carrier := by
  obtain ⟨g,hg,_⟩ := at_mark (first_mark v e)
  exact ⟨⟨g,(firstSite v e).2,hg,visit_site p v e owner atFlag⟩,hg⟩

theorem closed_middle_flag (p : Pieces d) (v : Visit d) (own : p.1=v.owner)
    (meets : (support d p ∩ v.middle).Nonempty) :
    ∃ e : Bool, v.coord (Flags.time v.1 e)∈support d p := by
  obtain ⟨x,hp,hm⟩ := meets
  have nondeleted : x∈remaining d p.1 := (parts d p.1).cover.le (mem_iUnion.mpr ⟨p.2,hp⟩)
  let k : Index d p.1 := ⟨v,own.symm⟩
  have he : x = v.left ∨ x = v.right := by
    by_contra hn
    apply nondeleted.2
    exact mem_iUnion.mpr ⟨k,hm,hn⟩
  rcases he with h|h
  · refine ⟨false,?_⟩
    change v.left∈support d p
    rw [← h]; exact hp
  · refine ⟨true,?_⟩
    change v.right∈support d p
    rw [← h]; exact hp

theorem middle_reaches_specified_cap (p : Pieces d) (v : Visit d) (own : p.1=v.owner)
    (meets : (support d p ∩ v.middle).Nonempty) : Nonempty (Gaps p (firstTag v)) := by
  obtain ⟨e,he⟩ := closed_middle_flag p v own meets
  obtain ⟨g,_⟩ := flag_reaches_gap p v e own he
  exact ⟨g⟩

theorem mixed_at_slot (p : Pieces d) (a b : Visit d) (oa : p.1=a.owner) (ob : p.1=b.owner)
    (ma : (support d p ∩ a.middle).Nonempty) (mb : (support d p ∩ b.middle).Nonempty)
    (color : firstTag a ≠ firstTag b) : Nonempty (Gaps p false) ∧ Nonempty (Gaps p true) := by
  have ha := middle_reaches_specified_cap p a oa ma
  have hb := middle_reaches_specified_cap p b ob mb
  cases m : firstTag a <;> cases n : firstTag b <;> simp_all

#print axioms middle_reaches_specified_cap
#print axioms mixed_at_slot
end RegularJordan.ActualSlots.Cap
