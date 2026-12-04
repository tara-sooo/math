import CurvedDudeney.Delta.RoundTwoCover

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta

abbrev CornerSlot {D : Three} (G : RetainedDiagram D) := Fin G.edgeCount × Bool

def slotPoint {D : Three} {G : RetainedDiagram D} (c : Placement)
    (a : CornerSlot G) : Plane := G.placedVertex c a.1 a.2

theorem slotLink_symm {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (c : Placement) {a b : CornerSlot G} (h : slotLink O c a b) :
    slotLink O c b a := by
  rcases a with ⟨e,x⟩
  rcases b with ⟨f,y⟩
  rcases h with ⟨ho,he⟩ | ⟨ht,hn,hy⟩
  · exact Or.inl ⟨ho.symm,he.symm⟩
  · have hi := O.involution (c,e)
    rw [ht] at hi
    have hf : O.twin (c,f) ≠ (c,f) := by
      rw [hi]
      intro he
      exact hn (ht.trans he.symm)
    have hb := O.bitSymmetric (c,e)
    rw [ht] at hb
    refine Or.inr ⟨hi,hf,?_⟩
    change x = (if O.flip (c,f) then !y else y)
    change y = (if O.flip (c,e) then !x else x) at hy
    rw [hb,hy]
    cases O.flip (c,e) <;> cases x <;> rfl

theorem slotLink_point {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (c : Placement) {a b : CornerSlot G} (h : slotLink O c a b) :
    slotPoint c a = slotPoint c b := by
  rcases a with ⟨e,x⟩
  rcases b with ⟨f,y⟩
  rcases h with ⟨ho,he⟩ | ⟨ht,hn,hy⟩
  · cases c with
    | source =>
      change G.placedVertex .source e x = G.placedVertex .source f y
      rw [(G.coordinates e x).1,(G.coordinates f y).1,he]
    | target =>
      change G.placedVertex .target e x = G.placedVertex .target f y
      rw [(G.coordinates e x).2,(G.coordinates f y).2,ho,he]
  · have h' := O.coords (c,e) x hn
    change G.placedVertex c e x = G.placedVertex c f y
    change y = (if O.flip (c,e) then !x else x) at hy
    rw [hy]
    simpa only [ht] using h'

theorem slotPath_symm {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (c : Placement) {a b : CornerSlot G}
    (h : Relation.ReflTransGen (slotLink O c) a b) :
    Relation.ReflTransGen (slotLink O c) b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (slotLink_symm O c h)).trans ih

theorem slotPath_point {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (c : Placement) {a b : CornerSlot G}
    (h : Relation.ReflTransGen (slotLink O c) a b) :
    slotPoint c a = slotPoint c b := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (slotLink_point O c h)

/-- Distinct virtual slots with equal numerical coordinates are not
identified unless the actual congruent/overlap germ incidence connects them.
Real slots use the actual physical point and never mix with virtual slots. -/
def tagRelation {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (c : Placement) (art : CornerSlot G → Bool) (a b : CornerSlot G) : Prop :=
  (art a = false ∧ art b = false ∧ slotPoint c a = slotPoint c b) ∨
  (art a = true ∧ art b = true ∧ Relation.ReflTransGen (slotLink O c) a b)

theorem tagRelation_refl {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (c : Placement) (art : CornerSlot G → Bool) (a : CornerSlot G) :
    tagRelation O c art a a := by
  cases h : art a with
  | false => exact Or.inl ⟨h,h,rfl⟩
  | true => exact Or.inr ⟨h,h,.refl⟩

theorem tagRelation_symm {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (c : Placement) (art : CornerSlot G → Bool) {a b : CornerSlot G}
    (h : tagRelation O c art a b) : tagRelation O c art b a := by
  rcases h with ⟨ha,hb,he⟩ | ⟨ha,hb,he⟩
  · exact Or.inl ⟨hb,ha,he.symm⟩
  · exact Or.inr ⟨hb,ha,slotPath_symm O c he⟩

theorem tagRelation_trans {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (c : Placement) (art : CornerSlot G → Bool) {a b d : CornerSlot G}
    (h : tagRelation O c art a b) (h' : tagRelation O c art b d) :
    tagRelation O c art a d := by
  rcases h with ⟨ha,hb,he⟩ | ⟨ha,hb,he⟩ <;>
    rcases h' with ⟨hb',hd,he'⟩ | ⟨hb',hd,he'⟩
  · exact Or.inl ⟨ha,hd,he.trans he'⟩
  · simp_all
  · simp_all
  · exact Or.inr ⟨ha,hd,he.trans he'⟩

def tagSetoid {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (c : Placement) (art : CornerSlot G → Bool) : Setoid (CornerSlot G) where
  r := tagRelation O c art
  iseqv := ⟨tagRelation_refl O c art,tagRelation_symm O c art,tagRelation_trans O c art⟩

theorem tagRelation_point {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (c : Placement) (art : CornerSlot G → Bool) {a b : CornerSlot G}
    (h : tagRelation O c art a b) : slotPoint c a = slotPoint c b := by
  rcases h with ⟨_,_,he⟩ | ⟨_,_,he⟩
  · exact he
  · exact slotPath_point O c he

theorem tagRelation_art {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (c : Placement) (art : CornerSlot G → Bool) {a b : CornerSlot G}
    (h : tagRelation O c art a b) : art a = art b := by
  rcases h with ⟨ha,hb,_⟩ | ⟨ha,hb,_⟩ <;> exact ha.trans hb.symm

/-- A finite numbering of the actual tagged quotient. Coordinates are a
readout of a class, not the key of the quotient on virtual slots. -/
structure TaggedSites {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (c : Placement) (art : CornerSlot G → Bool) where
  count : ℕ
  tag : CornerSlot G → Fin count
  point : Fin count → Plane
  artificial : Fin count → Bool
  exactTag : ∀ a b, tag a = tag b ↔ tagRelation O c art a b
  pointExact : ∀ a, point (tag a) = slotPoint c a
  artExact : ∀ a, artificial (tag a) = art a
  allTags : Function.Surjective tag

def taggedSites {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (c : Placement) (art : CornerSlot G → Bool) : TaggedSites O c art := by
  classical
  let S := tagSetoid O c art
  let Q := Quotient S
  let mk : CornerSlot G → Q := Quotient.mk S
  have hmk : Function.Surjective mk := by
    intro q
    induction q using Quotient.inductionOn with
    | _ a => exact ⟨a,rfl⟩
  letI : Fintype Q := Fintype.ofSurjective mk hmk
  let E := Fintype.equivFin Q
  let pt : Q → Plane := Quotient.lift (slotPoint c) (fun _ _ h => tagRelation_point O c art h)
  let ar : Q → Bool := Quotient.lift art (fun _ _ h => tagRelation_art O c art h)
  refine ⟨Fintype.card Q, fun a => E (mk a), fun i => pt (E.symm i),
    fun i => ar (E.symm i), ?_,?_,?_,?_⟩
  · intro a b
    constructor
    · intro h
      exact Quotient.exact (E.injective h)
    · intro h
      exact congrArg E (Quotient.sound h)
  · intro a
    rw [Equiv.symm_apply_apply]
    rfl
  · intro a
    rw [Equiv.symm_apply_apply]
    rfl
  · intro i
    obtain ⟨a,ha⟩ := hmk (E.symm i)
    exact ⟨a,by change E (mk a) = i; rw [ha,Equiv.apply_symm_apply]⟩

theorem taggedSites_real_iff {D : Three} {G : RetainedDiagram D} {O : Overlap G}
    {c : Placement} {art : CornerSlot G → Bool} (T : TaggedSites O c art)
    (a b : CornerSlot G) (ha : art a = false) (hb : art b = false) :
    T.tag a = T.tag b ↔ slotPoint c a = slotPoint c b := by
  rw [T.exactTag]
  simp [tagRelation,ha,hb]

theorem taggedSites_virtual_iff {D : Three} {G : RetainedDiagram D} {O : Overlap G}
    {c : Placement} {art : CornerSlot G → Bool} (T : TaggedSites O c art)
    (a b : CornerSlot G) (ha : art a = true) (hb : art b = true) :
    T.tag a = T.tag b ↔ Relation.ReflTransGen (slotLink O c) a b := by
  rw [T.exactTag]
  simp [tagRelation,ha,hb]

theorem taggedSites_link {D : Three} {G : RetainedDiagram D} {O : Overlap G}
    {c : Placement} {art : CornerSlot G → Bool} (T : TaggedSites O c art)
    (a b : CornerSlot G) (h : slotLink O c a b) (ha : art a = art b) :
    T.tag a = T.tag b := by
  cases hs : art a with
  | false => exact (taggedSites_real_iff T a b hs (ha.symm.trans hs)).2 (slotLink_point O c h)
  | true => exact (taggedSites_virtual_iff T a b hs (ha.symm.trans hs)).2 (.single h)

end CurvedDudeney.Delta
