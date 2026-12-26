import RegularJordan.ActualIncidence

/-! Physical coordinates of an arbitrary visit at either level. No point
of the open transported middle can lie in *any* actual remaining slot,
even if a different material is used to witness that remaining point.
This is the extra fact needed to count the leaves after cutting the real
horizontal graph. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set Function CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

def put (D : Dissection X Y 3) (b : Bool) (i : Fin 3) := (pull D b i).symm
def placed (d : System D) (b : Bool) (q : Pieces d) := put D b q.1 '' support d q
def middle (b : Bool) (v : Visit d) := put D b v.owner '' v.middle
def atTime (b : Bool) (v : Visit d) (t : ℝ) : Plane := put D b v.owner (v.coord t)
def level (p : Pieces d) (b : Bool) : Set Plane := {x | contains p (b,x)}
def tips (d : System D) (b : Bool) : Set Plane := range (fun a : Rect.R d × Bool => position d (Rect.point b a))

theorem put_frontier (b : Bool) (i : Fin 3) :
    put D b i '' frontier (D.pieces i) = frontier (piece D b i) := by
  cases b
  · exact Set.image_id _
  · exact (D.motion i).toHomeomorph.image_frontier _

theorem pos_formula (a : ActualSlots.State d) :
    position d a = put D a.level a.slot.1 a.intrinsic := by
  obtain ⟨b,q,x,hx⟩ := a
  cases b <;> rfl

theorem support_remains (q : Pieces d) {z : Plane} (hz : z∈support d q) :
    z∈remaining d q.1 := (parts d q.1).cover.le (mem_iUnion.mpr ⟨q.2,hz⟩)

theorem placed_frontier (b : Bool) (q : Pieces d) : placed d b q ⊆ frontier (piece D b q.1) := by
  rw [← put_frontier]
  exact image_mono (fun z hz => (support_remains q hz).1)

theorem middle_frontier (b : Bool) (v : Visit d) : middle b v ⊆ frontier (piece D b v.owner) := by
  rw [← put_frontier]
  exact image_mono ((Visit.family d v.owner).2.2.1 ⟨v,rfl⟩)

theorem in_level (p : Pieces d) (b : Bool) (x : Plane) :
    x∈level p b ↔ ∃ q : Pieces d, linked p q ∧ x∈placed d b q := by
  constructor
  · rintro ⟨a,ha,e⟩
    have hb : a.level=b := congrArg Prod.fst e
    have hx : position d a=x := congrArg Prod.snd e
    refine ⟨a.slot,ha,a.intrinsic,a.inside,?_⟩
    rw [pos_formula,hb] at hx
    exact hx
  · rintro ⟨q,hq,y,hy,rfl⟩
    let a : ActualSlots.State d := ⟨b,q,y,hy⟩
    exact ⟨a,hq,Prod.ext rfl (pos_formula a)⟩

theorem linked_of_placed {p q : Pieces d} {b : Bool} {x : Plane} (hx : x∈level p b)
    (hq : x∈placed d b q) : linked p q := by
  obtain ⟨a,al,ap⟩ := hx
  obtain ⟨y,hy,ey⟩ := hq
  let c : ActualSlots.State d := ⟨b,q,y,hy⟩
  have ec : site c=(b,x) := Prod.ext rfl ((pos_formula c).trans ey)
  exact extend (a:=a) (c:=c) al (ap.trans ec.symm)

theorem component_tips (p : Pieces d) (b : Bool) (x : Plane) :
    x∈range (Rect.coord p b) ↔ x∈tips d b ∧ x∈level p b := by
  constructor
  · rintro ⟨⟨⟨a,al⟩,c⟩,rfl⟩
    exact ⟨⟨(a,c),rfl⟩,Rect.point b (a,c),al,rfl⟩
  · rintro ⟨⟨⟨a,c⟩,rfl⟩,h⟩
    let w := Rect.point b (a,c)
    have cut : position d w∈placed d b a.val := ⟨w.intrinsic,w.inside,(pos_formula w).symm⟩
    exact ⟨(⟨a,linked_of_placed h cut⟩,c),rfl⟩

theorem time_state (b : Bool) (v : Visit d) {t : ℝ} (ht : t∈v.1.1.1) :
    ∃ u : Dynamics.State d, u.1.1=b ∧ intrinsic d u=(v.owner,v.coord t) := by
  obtain ⟨x,_,_,_,_,he⟩ := v.actual ht
  let u := (F d)^[v.2.val] x
  by_cases h : u.1.1=b
  · exact ⟨u,h,he⟩
  have htag : (congruence d u).1.1 = !u.1.1 := by
    generalize u = a
    obtain ⟨⟨c,i,y⟩,hy⟩ := a
    cases c <;> rfl
  refine ⟨congruence d u,?_,(intrinsic_congruence d u).trans he⟩
  rw [htag]
  cases hc:u.1.1 <;> cases b <;> first | rfl | exact (h hc).elim

theorem key_position {u : Dynamics.State d} {b : Bool} {i : Fin 3} {y : Plane}
    (tag : u.1.1=b) (key : intrinsic d u=(i,y)) :
    u.1.2.1=i ∧ u.1.2.2=put D b i y := by
  rw [intrinsic_formula,tag] at key
  obtain ⟨hi,hy⟩ := Prod.mk.inj key
  refine ⟨hi,?_⟩
  rw [hi] at hy
  exact ((pull D b i).symm_apply_apply u.1.2.2).symm.trans (congrArg (pull D b i).symm hy)

private theorem other_state (u : Dynamics.State d) (ns : u∉singular d) (j : Fin 3)
    (hj : u.1.2.2∈piece D u.1.1 j) :
    ∃ w : Dynamics.State d, (w=u ∨ w=seam d u) ∧ w.1.2.1=j := by
  by_cases eq : u.1.2.1=j
  · exact ⟨u,Or.inl rfl,eq⟩
  let H := partition D u.1.1
  have hi := (H.closed _).closure_eq.le (frontier_subset_closure (state_frontier d u))
  have ha : ordinary d u.1.1 u.1.2.2 := by
    refine ⟨?_,ns⟩
    by_contra out
    have rim : u.1.2.2∈frontier (Dynamics.host X Y u.1.1) := ⟨subset_closure (H.subset_host _ hi),out⟩
    change u.1.2.2∉Physical.sites (d.cuts u.1.1) at ns
    exact ns (Finset.mem_union_left _ ((Physical.mem_rimSites H (d.cuts u.1.1) _).mpr
      ⟨rim,Physical.two_le_owners eq hi hj⟩))
  have rel : mateRel d u.1.1 u.1.2.2 u.1.2.1 j := by rw [mateRel,if_pos ha]; exact ⟨eq,hi,hj⟩
  exact ⟨seam d u,Or.inr rfl,(mate_exists d u).unique (seam_spec d u) rel⟩

theorem open_middle_out (b : Bool) (v : Visit d) {t : ℝ} (ht : t∈Ioo v.1.lo v.1.hi)
    (q : Pieces d) : atTime b v t ∉ placed d b q := by
  have reg := v.1.trim.2 (show t∈Icc v.1.lo v.1.hi from ⟨ht.1.le,ht.2.le⟩)
  obtain ⟨u,tag,key⟩ := time_state b v reg
  have ctr : v.1.crosses t u := ⟨v.2,key⟩
  have cpos : u.1.2.2=atTime b v t := (key_position tag key).2
  intro inSlot
  have h := (partition D b).closed q.1 |>.closure_eq.le (frontier_subset_closure (placed_frontier b q inSlot))
  obtain ⟨w,hw,wi⟩ := other_state u (v.1.at_seam reg u ctr).2 q.1 (by simpa only [tag,cpos] using h)
  have wb : w.1.1=b := hw.elim (fun eq => eq ▸ tag) (fun eq => eq ▸ tag)
  have wx : w.1.2.2=atTime b v t := hw.elim (fun eq => eq ▸ cpos) (fun eq => eq ▸ cpos)
  have cross : v.1.crosses t w := hw.elim (fun eq => eq ▸ ctr) (fun eq => eq ▸ (v.1.at_seam reg u ctr).1)
  obtain ⟨y,hy,ey⟩ := inSlot
  have wk : intrinsic d w=(q.1,y) := by
    rw [intrinsic_formula,wb,wi,wx,← ey]; exact Prod.ext rfl ((pull D b q.1).apply_symm_apply y)
  have sur : survives w := by unfold survives; rw [wk]; exact support_remains q hy
  exact (survives_iff w).mp sur ⟨v.1,t,ht,cross⟩

theorem middle_hits_end (p : Pieces d) (b : Bool) (v : Visit d) {x : Plane}
    (hm : x∈middle b v) (hl : x∈level p b) : x=atTime b v v.1.lo ∨ x=atTime b v v.1.hi := by
  obtain ⟨z,⟨t,ht,rfl⟩,rfl⟩ := hm
  rcases ht.1.eq_or_lt with e|h
  · exact Or.inl (congrArg (atTime b v) e.symm)
  rcases ht.2.eq_or_lt with e|k
  · exact Or.inr (congrArg (atTime b v) e)
  obtain ⟨q,_,hq⟩ := (in_level p b _).mp hl
  exact (open_middle_out b v ⟨h,k⟩ q hq).elim

#print axioms component_tips
#print axioms open_middle_out
#print axioms middle_hits_end
end RegularJordan.ActualSlots.HLevel
