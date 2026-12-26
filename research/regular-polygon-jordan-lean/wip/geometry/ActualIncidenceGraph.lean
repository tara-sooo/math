import RegularJordan.ActualIncidence

/-! The vertical multigraph of a *specified actual residual component*.
Each numbered surviving slot is an edge, even when two motions coincide.
Horizontal vertices are the genuine regions occupied by its placed slots;
there are no artificial seam or connectivity hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Graph
open CurvedDudeney RegularPolygonJordan Set Relation Incidence
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : Dynamics.System D}

abbrev Edge (p : Pieces d) := {q : Pieces d // linked p q}
abbrev reg (d : Dynamics.System D) := SlotMotion.regionAt (label d) D.motion (support d)
abbrev Level (p : Pieces d) (b : Bool) := range (fun q : Edge p => reg d b q.val)
abbrev Vertex (p : Pieces d) := Level p false ⊕ Level p true
def src (p : Pieces d) (q : Edge p) : Vertex p := .inl ⟨_,q,rfl⟩
def dst (p : Pieces d) (q : Edge p) : Vertex p := .inr ⟨_,q,rfl⟩
def seed (p : Pieces d) : Edge p := ⟨p,.refl⟩
def root (p : Pieces d) : Vertex p := src p (seed p)
abbrev Path (p : Pieces d) := Walk (src p) (dst p)

instance finiteLevel (p : Pieces d) (b : Bool) : Finite (Level p b) :=
  finite_range _

theorem regions_touch {i j : Pieces d} (h : (traceSites i ∩ traceSites j).Nonempty) :
    ∃ b, reg d b i = reg d b j := by
  obtain ⟨_,⟨⟨b,i',x,hx⟩,rfl,rfl⟩,⟨⟨c,j',y,hy⟩,rfl,he⟩⟩ := h
  have hb : c = b := congrArg Prod.fst he
  subst c
  have hxy : SlotMotion.mapAt (label d) D.motion b j' y =
    SlotMotion.mapAt (label d) D.motion b i' x := congrArg Prod.snd he
  exact ⟨b,SlotMotion.same_region (label d) D.motion (support d)
    (support_closed d) (support_connected d) b ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩⟩

theorem endpoints_reachable (p q : Pieces d) (hq : linked p q) :
    Nonempty (Path p (root p) (src p ⟨q,hq⟩)) ∧
    Nonempty (Path p (root p) (dst p ⟨q,hq⟩)) := by
  induction hq with
  | refl => exact ⟨⟨.nil _⟩,⟨.forward _ (.nil _)⟩⟩
  | @tail v w before step ih =>
    obtain ⟨b,eq⟩ := regions_touch step
    let k : Edge p := ⟨v,before⟩
    let l : Edge p := ⟨w,before.tail step⟩
    cases b
    · have eh : src p k = src p l := congrArg Sum.inl (Subtype.ext eq)
      obtain ⟨P⟩ := ih.1
      have Q : Path p (root p) (src p l) := eh ▸ P
      exact ⟨⟨Q⟩,⟨.forward l Q⟩⟩
    · have eh : dst p k = dst p l := congrArg Sum.inr (Subtype.ext eq)
      obtain ⟨P⟩ := ih.2
      have Q : Path p (root p) (dst p l) := eh ▸ P
      exact ⟨⟨.back l Q⟩,⟨Q⟩⟩

theorem connected (p : Pieces d) (v : Vertex p) : Nonempty (Path p (root p) v) := by
  rcases v with ⟨_,q,rfl⟩|⟨_,q,rfl⟩
  · exact (endpoints_reachable p q.val q.2).1
  · exact (endpoints_reachable p q.val q.2).2

abbrev Whole (p : Pieces d) := {q : Edge p // IsEmpty (Index d q.val.1)}

def kind (p : Pieces d) : Edge p ≃ Rect.Selected p ⊕ Whole p where
  toFun q := if h : Nonempty (Index d q.val.1) then .inl ⟨⟨q.val,h⟩,q.2⟩
    else .inr ⟨q,not_nonempty_iff.mp h⟩
  invFun
    | .inl q => ⟨q.val.val,q.2⟩
    | .inr q => q.val
  left_inv q := by by_cases h : Nonempty (Index d q.val.1) <;> simp [h]
  right_inv q := by
    rcases q with ⟨⟨q,h⟩,h'⟩|⟨q,h⟩
    · simp [h]
    · simp [not_nonempty_iff.mpr h]

theorem edge_count (p : Pieces d) :
    Nat.card (Edge p) = Nat.card (Rect.Selected p) + Nat.card (Whole p) := by
  rw [Nat.card_congr (kind p),Nat.card_sum]

def whereAt (p : Pieces d) (a : State d) (ha : linked p a.slot) : Vertex p :=
  if a.level then dst p ⟨a.slot,ha⟩ else src p ⟨a.slot,ha⟩

theorem contact {p : Pieces d} {a c : State d} (ha : linked p a.slot) (hc : linked p c.slot)
    (tag : a.level = c.level) (pos : position d a = position d c) :
    whereAt p a ha = whereAt p c hc := by
  obtain ⟨b,q,x,hx⟩ := a
  obtain ⟨z,r,y,hy⟩ := c
  change b=z at tag
  subst z
  have he := SlotMotion.same_region (label d) D.motion (support d) (support_closed d)
    (support_connected d) b (d:=q) (e:=r)
    ⟨x,hx,rfl⟩ ⟨y,hy,pos.symm⟩
  cases b
  · exact congrArg Sum.inl (Subtype.ext he)
  · exact congrArg Sum.inr (Subtype.ext he)

def owner {p : Pieces d} (e : Edge p) : Fin 3 := e.val.1

/-- A legal physical path projects into this particular component. It
carries its exact starting coordinate to its exact ending coordinate. -/
theorem project {p : Pieces d} {a c : State d} (ha : linked p a.slot)
    (path : ReflTransGen (Move d) a c) :
    ∃ w : Path p (whereAt p a ha) (whereAt p c (walk_stays ha path)),
      w.place owner D.motion (position d a) = position d c := by
  induction path with
  | refl => exact ⟨.nil _,rfl⟩
  | @tail u v prev step ih =>
    obtain ⟨w,hw⟩ := ih
    have hu := walk_stays ha prev
    have hv := walk_stays ha (prev.tail step)
    cases step with
    | contact tag pos =>
      let e := contact hu hv tag pos
      refine ⟨w.append (SlotMotion.stay e),?_⟩
      exact (SlotMotion.append_place _ _ _ _ _).trans ((SlotMotion.stay_place e _ _ _).trans (hw.trans pos))
    | forward k x hx =>
      let ed : Edge p := ⟨k,hu⟩
      exact ⟨@Walk.forward (Vertex p) (Edge p) (src p) (dst p) _ ed w,congrArg (D.motion k.1) hw⟩
    | back k x hx =>
      let ed : Edge p := ⟨k,hu⟩
      exact ⟨@Walk.back (Vertex p) (Edge p) (src p) (dst p) _ ed w,(congrArg (D.motion k.1).symm hw).trans
        ((D.motion k.1).symm_apply_apply x)⟩

#print axioms connected
#print axioms edge_count
#print axioms project
end RegularJordan.ActualSlots.Graph
