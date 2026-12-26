import CurvedJ3.ActualCapPorts
import RegularJordan.ActualIncidence

/-! # The residual cap lies in the actual finite union of residual slots

The open middle removed on the rim is exactly the one carried by the
true owner. This includes the endpoints, at which the closed residual
owner is retained, and also unselected points of the original rim.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function MiddleSlots
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

abbrev Port (d : System D) (b : Bool) := CapPort.Port d b
abbrev rim (_d : System D) (b : Bool) := frontier (Dynamics.host X Y b)
def mid (z : Port d b) := CapPort.middle z.1
def l (z : Port d b) := CapPort.left z.1
def r (z : Port d b) := CapPort.right z.1
def marked (d : System D) (b : Bool) := marks (l (d := d) (b := b)) r
def residual (d : System D) (b : Bool) := residue (rim d b) (mid (d := d) (b := b)) l r

def place (D : Dissection X Y 3) (b : Bool) (i : Fin 3) : Plane ≃ᵢ Plane := (pull D b i).symm

theorem read_place (u : Dynamics.State d) :
    place D u.1.1 u.1.2.1 (intrinsic d u).2 = u.1.2.2 := by
  rw [intrinsic_formula]
  exact IsometryEquiv.symm_apply_apply _ _

theorem placed_piece (b : Bool) (i : Fin 3) : place D b i '' D.pieces i = piece D b i := by
  cases b
  · change id '' D.pieces i = D.pieces i
    exact image_id _
  · rfl

/-- A point may be on a curved owner or a true corner; there need not
be a selected state above it. This lift is only to its original circle. -/
theorem owner_at {b : Bool} {x : Plane} (hx : x ∈ rim d b) :
    ∃ i : Fin 3, ∃ y ∈ frontier (D.pieces i), place D b i y = x := by
  let H := partition D b
  obtain ⟨i,hi⟩ := mem_iUnion.mp (H.cover.ge (H.closed_host.closure_eq.le (frontier_subset_closure hx)))
  have hf : x ∈ frontier (piece D b i) := ⟨subset_closure hi,fun h => hx.2 (interior_mono (H.subset_host i) h)⟩
  have eq : place D b i '' frontier (D.pieces i) = frontier (piece D b i) := calc
    _ = frontier (place D b i '' D.pieces i) := (place D b i).toHomeomorph.image_frontier _
    _ = _ := congrArg frontier (placed_piece b i)
  exact ⟨i,eq.ge hf⟩

theorem at_level (v : Visit d) (b : Bool) {t : ℝ} (ht : t ∈ v.1.1.1) :
    ∃ u : Dynamics.State d, u.1.1=b ∧ u.1.2.2=place D b v.owner (v.coord t) ∧ v.1.crosses t u := by
  obtain ⟨x,_,_,_,_,hi⟩ := v.actual ht
  let a := (F d)^[v.2.val] x
  have ha : intrinsic d a = (v.owner,v.coord t) := hi
  have pick : ∃ u : Dynamics.State d, u.1.1=b ∧ intrinsic d u = (v.owner,v.coord t) := by
    by_cases hb : a.1.1 = b
    · exact ⟨a,hb,ha⟩
    refine ⟨congruence d a,?_,(intrinsic_congruence d a).trans ha⟩
    have eq : (congruence d a).1.1 = !a.1.1 := by
      generalize a = z
      obtain ⟨⟨c,i,p⟩,h⟩ := z
      cases c <;> rfl
    rw [eq]
    cases hc : a.1.1 <;> cases b <;> first | rfl | exact (hb hc).elim
  obtain ⟨u,hb,hu⟩ := pick
  have own : u.1.2.1 = v.owner := by
    have hh := congrArg Prod.fst hu
    rwa [intrinsic_formula] at hh
  have loc := (read_place u).symm
  rw [hb,own,hu] at loc
  exact ⟨u,hb,loc,⟨v.2,hu⟩⟩

theorem open_mid {z : Port d b} :
    CapPort.point z.1 '' Ioo z.1.1.lo z.1.1.hi = mid z \ {l z,r z} := by
  let g := CapPort.point z.1
  have inj : Injective g := (z.1.1.route.point_isometry _).injective
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩,?_⟩
    rintro (h|h)
    · exact ht.1.ne' (inj h)
    · exact ht.2.ne (inj h)
  · rintro ⟨⟨t,ht,rfl⟩,ne⟩
    refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,rfl⟩
    · intro e; exact ne (Or.inl (congrArg g e.symm))
    · intro e; exact ne (Or.inr (congrArg g e))

theorem removed_projects {b : Bool} {i : Fin 3} {y : Plane}
    (hy : y ∈ ⋃ j : Index d i, ActualSlots.mid d i j \ {ActualSlots.l d i j,ActualSlots.r d i j})
    (hr : place D b i y ∈ rim d b) :
    ∃ z : Port d b, place D b i y ∈ mid z \ {l z,r z} := by
  obtain ⟨k,⟨t,ht,et⟩,hn⟩ := mem_iUnion.mp hy
  let v := k.1
  change v.coord t = y at et
  change y ∉ ({v.coord v.1.lo,v.coord v.1.hi} : Set Plane) at hn
  have ho : t ∈ Ioo v.1.lo v.1.hi := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
    · intro h
      exact hn (Or.inl (et.symm.trans (congrArg v.coord h.symm)))
    · intro h
      exact hn (Or.inr (et.symm.trans (congrArg v.coord h)))
  obtain ⟨u,hb,hx,hc⟩ := at_level v b (v.1.trim.2 ht)
  have hown : v.owner=i := k.2
  rw [hown,et] at hx
  have hex : u ∈ exterior d := by
    change u.1.2.2 ∈ frontier (Dynamics.host X Y u.1.1)
    rw [hb,hx]; exact hr
  obtain ⟨e,he,hp⟩ := CapPort.only_ends v.1 (v.1.trim.2 ht) hex hc
  let z : Port d b := ⟨(v.1,e),he.trans hb⟩
  exact ⟨z,(open_mid (z := z)).le ⟨t,ho,hp.trans hx⟩⟩

/-- Every surviving cap point belongs to an actual surviving slot,
including uncut regions; no independent horizontal-coverage premise. -/
theorem residual_realized {b : Bool} {x : Plane} (h : x ∈ residual d b) :
    ∃ a : ActualSlots.State d, site a = (b,x) := by
  obtain ⟨i,y,hy,ey⟩ := owner_at (d := d) h.1
  have survive : y ∈ remaining d i := by
    refine ⟨hy,?_⟩
    intro hr
    obtain ⟨z,hz⟩ := removed_projects hr (ey ▸ h.1)
    exact h.2 (mem_iUnion.mpr ⟨z,ey ▸ hz⟩)
  obtain ⟨a,ha,_,_,hp⟩ := point_in_slot d survive b
  refine ⟨a,Prod.ext ha (hp.trans ?_)⟩
  cases b
  · exact ey
  · exact ey

def hset (d : System D) (b : Bool) (p : Pieces d) :=
  SlotMotion.placed (label d) D.motion (support d) b p

theorem hset_iff {b : Bool} {x : Plane} {p : Pieces d} :
    x ∈ hset d b p ↔ ∃ a : ActualSlots.State d, a.slot = p ∧ site a=(b,x) := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨b,p,y,hy⟩,rfl,rfl⟩
  · rintro ⟨⟨c,q,y,hy⟩,rfl,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨y,hy,rfl⟩

theorem linked_at {p : Pieces d} {b : Bool} {G : Set Plane} (conn : IsPreconnected G)
    (cover : G ⊆ residual d b) {x : Plane} (hx : x ∈ G) (hxP : contains p (b,x)) :
    ∀ y ∈ G, contains p (b,y) := by
  intro y hy
  obtain ⟨a,ha,ea⟩ := hxP
  obtain ⟨c,ec⟩ := residual_realized (cover hy)
  have hp (q : Pieces d) : IsPreconnected (hset d b q) :=
    (support_connected d q).image _ (SlotMotion.mapAt (label d) D.motion b q).continuous.continuousOn
  have hc (q : Pieces d) : IsClosed (hset d b q) :=
    (SlotMotion.mapAt (label d) D.motion b q).toHomeomorph.isClosedMap _ (support_closed d q)
  have cov : G ⊆ ⋃ j, hset d b j := by
    intro z hz
    obtain ⟨w,hw⟩ := residual_realized (cover hz)
    exact mem_iUnion.mpr ⟨w.slot,hset_iff.mpr ⟨w,rfl,hw⟩⟩
  have h := ClosedIncidence.slot_reach (hset d b) hc hp conn cov
    (hset_iff.mpr ⟨a,rfl,ea⟩) hx (hset_iff.mpr ⟨c,rfl,ec⟩) hy
  refine ⟨c,?_,ec⟩
  apply ha.trans
  apply Relation.ReflTransGen.mono (r := fun q k => (hset d b q ∩ hset d b k).Nonempty) _ _ _ h
  rintro q k ⟨z,hq,hk⟩
  obtain ⟨u,hu,eu⟩ := hset_iff.mp hq
  obtain ⟨w,hw,ew⟩ := hset_iff.mp hk
  exact ⟨(b,z),⟨u,hu,eu⟩,⟨w,hw,ew⟩⟩

#print axioms removed_projects
#print axioms residual_realized
#print axioms linked_at
end RegularJordan.ActualSlots.Cap
