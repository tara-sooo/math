import CurvedDudeney.TaggedProjection

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta

/-- Extending a rewrite by untouched edges preserves actual tags and
all local authorization conditions. -/
theorem taggedRewrite_context {R : Type} {K : Subfield ℝ}
    {fa : List R → List R → Zeta.Point → Zeta.Point → Zeta.Point → Prop}
    {ta : R → R → Zeta.Point → Zeta.Point → Prop}
    {es fs : List (TaggedEdge R)} (h : TaggedRewrite K fa ta es fs)
    (pre post : List (TaggedEdge R)) :
    TaggedRewrite K fa ta (pre ++ es ++ post) (pre ++ fs ++ post) := by
  induction h with
  | refl es => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | perm hp => exact .perm ((hp.append_left pre).append_right post)
  | flat p q a b v w z ha hf =>
    simpa only [List.append_assoc, List.cons_append] using
      (TaggedRewrite.flat (K := K) (flatAllowed := fa) (twinAllowed := ta)
        (pre ++ p) (q ++ post) a b v w z ha hf)
  | split p q a b v w z ha hf =>
    simpa only [List.append_assoc, List.cons_append] using
      (TaggedRewrite.split (K := K) (flatAllowed := fa) (twinAllowed := ta)
        (pre ++ p) (q ++ post) a b v w z ha hf)
  | twin p q a b v w ha =>
    simpa only [List.append_assoc, List.cons_append] using
      (TaggedRewrite.twin (K := K) (flatAllowed := fa) (twinAllowed := ta)
        (pre ++ p) (q ++ post) a b v w ha)

/-- Raw cancellation uses a finite list of distinct paired occurrence IDs.
The equality of numerical coordinates does not authorize a cancellation. -/
structure RawTwinPair (R : Type) where
  a : R
  b : R
  v : Zeta.Point
  w : Zeta.Point

def RawTwinPair.edges {R : Type} (p : RawTwinPair R) : List (TaggedEdge R) :=
  [⟨[p.a],(p.v,p.w)⟩, ⟨[p.b],(p.w,p.v)⟩]

theorem cancel_raw_pairs {R : Type} {K : Subfield ℝ}
    {fa : List R → List R → Zeta.Point → Zeta.Point → Zeta.Point → Prop}
    {ta : R → R → Zeta.Point → Zeta.Point → Prop}
    (pairs : List (RawTwinPair R)) (outer : List (TaggedEdge R))
    (valid : ∀ p ∈ pairs, ta p.a p.b p.v p.w) :
    TaggedRewrite K fa ta (pairs.flatMap RawTwinPair.edges ++ outer) outer := by
  induction pairs with
  | nil => exact .refl _
  | cons p ps ih =>
    have hp := valid p (by simp)
    have hps := ih (fun q hq => valid q (by simp [hq]))
    apply TaggedRewrite.trans ?_ hps
    simpa only [List.flatMap_cons, RawTwinPair.edges, List.append_assoc,
      List.cons_append, List.nil_append] using
      (TaggedRewrite.twin (K := K) (flatAllowed := fa) (twinAllowed := ta)
        [] (ps.flatMap RawTwinPair.edges ++ outer) p.a p.b p.v p.w hp)

/-- Merge an ordered chain of tagged intervals. Every actual flat deletion
is individually justified by the authorized carrier and its K-direction. -/
inductive FlatChain {R : Type} (K : Subfield ℝ)
    (fa : List R → List R → Zeta.Point → Zeta.Point → Zeta.Point → Prop) :
    List (TaggedEdge R) → TaggedEdge R → Prop
  | single (e : TaggedEdge R) : FlatChain K fa [e] e
  | step {es : List (TaggedEdge R)} {a b : List R} {v w z : Zeta.Point}
      (h : FlatChain K fa es ⟨a,(v,w)⟩)
      (ha : fa a b v w z) (hf : Zeta.FlatOver K v w z) :
      FlatChain K fa (es ++ [⟨b,(w,z)⟩]) ⟨a++b,(v,z)⟩

theorem FlatChain.merge {R : Type} {K : Subfield ℝ}
    {fa : List R → List R → Zeta.Point → Zeta.Point → Zeta.Point → Prop}
    {ta : R → R → Zeta.Point → Zeta.Point → Prop}
    {es : List (TaggedEdge R)} {e : TaggedEdge R}
    (h : FlatChain K fa es e) : TaggedRewrite K fa ta es [e] := by
  induction h with
  | single e => exact .refl _
  | @step es a b v w z h ha hf ih =>
    have h1 := taggedRewrite_context ih [] [⟨b,(w,z)⟩]
    simp only [List.nil_append, List.singleton_append] at h1
    exact .trans h1 (.flat [] [] a b v w z ha hf)

theorem FlatChain.split {R : Type} {K : Subfield ℝ}
    {fa : List R → List R → Zeta.Point → Zeta.Point → Zeta.Point → Prop}
    {ta : R → R → Zeta.Point → Zeta.Point → Prop}
    {es : List (TaggedEdge R)} {e : TaggedEdge R}
    (h : FlatChain K fa es e) : TaggedRewrite K fa ta [e] es := by
  induction h with
  | single e => exact .refl _
  | @step es a b v w z h ha hf ih =>
    have h1 := taggedRewrite_context ih [] [⟨b,(w,z)⟩]
    simp only [List.nil_append, List.singleton_append] at h1
    exact .trans (.split [] [] a b v w z ha hf) h1

/-- A batch of retained-edge chains can be expanded without changing
the tag multiset of any chain. -/
theorem expand_flat_chains {R : Type} {K : Subfield ℝ}
    {fa : List R → List R → Zeta.Point → Zeta.Point → Zeta.Point → Prop}
    {ta : R → R → Zeta.Point → Zeta.Point → Prop}
    (edges : List (TaggedEdge R)) (pieces : TaggedEdge R → List (TaggedEdge R))
    (h : ∀ e ∈ edges, FlatChain K fa (pieces e) e) :
    TaggedRewrite K fa ta edges (edges.flatMap pieces) := by
  induction edges with
  | nil => exact .refl _
  | cons e es ih =>
    have he := (h e (by simp)).split (ta := ta)
    have hs := ih (fun f hf => h f (by simp [hf]))
    have h1 := taggedRewrite_context he [] es
    have h2 := taggedRewrite_context hs (pieces e) []
    simp only [List.nil_append, List.singleton_append] at h1
    simp only [List.append_nil] at h2
    exact .trans h1 h2

/-- Event-independent construction of the actual rewrite from local
splits, raw pairing inventory, and the final outer-side merges. Unlike
ProjectionProvenance this record contains no whole rewrite assumption. -/
theorem raw_rewrite_from_local {R : Type} {K : Subfield ℝ}
    {fa : List R → List R → Zeta.Point → Zeta.Point → Zeta.Point → Prop}
    {ta : R → R → Zeta.Point → Zeta.Point → Prop}
    (retained outer : List (TaggedEdge R))
    (pieces : TaggedEdge R → List (TaggedEdge R))
    (pairs : List (RawTwinPair R)) (boundary : List (TaggedEdge R))
    (split : ∀ e ∈ retained, FlatChain K fa (pieces e) e)
    (inventory : (retained.flatMap pieces).Perm (pairs.flatMap RawTwinPair.edges ++ boundary))
    (valid : ∀ p ∈ pairs, ta p.a p.b p.v p.w)
    (outerPieces : TaggedEdge R → List (TaggedEdge R))
    (outerChain : ∀ e ∈ outer, FlatChain K fa (outerPieces e) e)
    (outerInventory : boundary.Perm (outer.flatMap outerPieces)) :
    TaggedRewrite K fa ta retained outer := by
  apply TaggedRewrite.trans (expand_flat_chains retained pieces split)
  apply TaggedRewrite.trans (.perm inventory)
  apply TaggedRewrite.trans (cancel_raw_pairs pairs boundary valid)
  apply TaggedRewrite.trans (.perm outerInventory)
  clear inventory outerInventory
  induction outer with
  | nil => exact .refl _
  | cons e es ih =>
    have h1 := taggedRewrite_context ((outerChain e (by simp)).merge (ta := ta))
      [] (es.flatMap outerPieces)
    have h2 := taggedRewrite_context (ih (fun f hf => outerChain f (by simp [hf]))) [e] []
    simp only [List.nil_append, List.singleton_append] at h1
    simp only [List.append_nil, List.singleton_append] at h2
    exact .trans h1 h2

/-- A multi-tag edge whose tag is forbidden from every flat rewrite
cannot disappear by a singleton twin cancellation. This records precisely
why arbitrary extra ordinary straight subdivisions require either a
minimal-refinement invariant or a paired multi-token cancellation rule. -/
theorem locked_bundle_survives {R : Type} {K : Subfield ℝ}
    {fa : List R → List R → Zeta.Point → Zeta.Point → Zeta.Point → Prop}
    {ta : R → R → Zeta.Point → Zeta.Point → Prop}
    {es fs : List (TaggedEdge R)} (h : TaggedRewrite K fa ta es fs)
    (a : R) (e : TaggedEdge R) (ha : a ∈ e.tags) (hlen : 1 < e.tags.length)
    (locked : ∀ u v x y z, a ∈ u ++ v → ¬ fa u v x y z)
    (he : e ∈ es) : e ∈ fs := by
  induction h with
  | refl es => exact he
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ he)
  | perm hp => exact hp.subset he
  | flat pre post u v x y z hf _ =>
    simp only [List.mem_append, List.mem_cons] at he ⊢
    rcases he with hp | he | he | hp
    · exact Or.inl hp
    · subst e
      exact (locked u v x y z (List.mem_append.mpr (Or.inl ha)) hf).elim
    · subst e
      exact (locked u v x y z (List.mem_append.mpr (Or.inr ha)) hf).elim
    · exact Or.inr (Or.inr hp)
  | split pre post u v x y z hf _ =>
    simp only [List.mem_append, List.mem_cons] at he ⊢
    rcases he with hp | he | hp
    · exact Or.inl hp
    · subst e
      exact (locked u v x y z ha hf).elim
    · exact Or.inr (Or.inr (Or.inr hp))
  | twin pre post u v x y hf =>
    simp only [List.mem_append, List.mem_cons] at he ⊢
    rcases he with hp | he | he | hp
    · exact Or.inl hp
    · subst e
      simp at hlen
    · subst e
      simp at hlen
    · exact Or.inr hp

end CurvedDudeney.Delta
