import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.Defs

/-!
# Actual endpoint-edge cancellation in the two-layer motion graph

In the action graph for two labeled placements the physical edge is
identified not by its owner alone, but by the pair (owner, actual
source-level coordinate). Forward and backward traversal of this
edge therefore give the same key even with orientation reversal.
This purely algebraic passage applies to the words of all *legal*
boundary walks; it does not declare that every formal walk is legal.
-/
namespace CurvedJ3.PhysicalGap
variable {J X : Type*}
abbrev Dart (J : Type*) := J × Bool
abbrev Word (J : Type*) := List (Dart J)

def flip (d : Dart J) : Dart J := (d.1,!d.2)

def step (f : J → X ≃ X) (x : X) (d : Dart J) : X :=
  if d.2 then f d.1 x else (f d.1).symm x

/-- Intrinsic source coordinate and owner: the actual edge identifier. -/
def edgeKey (f : J → X ≃ X) (x : X) (d : Dart J) : J × X :=
  (d.1,if d.2 then x else (f d.1).symm x)

@[simp] theorem step_flip (f : J → X ≃ X) (x : X) (d : Dart J) :
    step f (step f x d) (flip d) = x := by
  obtain ⟨j,b⟩ := d; cases b <;> simp [step,flip]

@[simp] theorem edgeKey_flip (f : J → X ≃ X) (x : X) (d : Dart J) :
    edgeKey f (step f x d) (flip d) = edgeKey f x d := by
  obtain ⟨j,b⟩ := d; cases b <;> simp [step,flip,edgeKey]

def walk (f : J → X ≃ X) (x : X) : Word J → X
  | [] => x
  | d::v => walk f (step f x d) v

theorem walk_append (f : J → X ≃ X) (x : X) (u v : Word J) :
    walk f x (u++v) = walk f (walk f x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons d u h => exact h (step f x d)

def inverse : Word J → Word J
  | [] => []
  | d::u => inverse u ++ [flip d]

theorem walk_inverse (f : J → X ≃ X) (x : X) (u : Word J) :
    walk f (walk f x u) (inverse u) = x := by
  induction u generalizing x with
  | nil => rfl
  | cons d u h =>
    change walk f (walk f (step f x d) u) (inverse u ++ [flip d])=x
    rw [walk_append,h]
    exact step_flip f x d

/-- Whether the individual physical edge `k` has been traversed an
odd number of times. No finiteness, discreteness or countability of
the coordinate space is needed. -/
def usage [DecidableEq (J × X)] (f : J → X ≃ X) (k : J × X) (x : X) : Word J → Bool
  | [] => false
  | d::v => decide (edgeKey f x d=k) ^^ usage f k (step f x d) v

variable [DecidableEq (J × X)]

theorem usage_append (f : J → X ≃ X) (k : J × X) (x : X) (u v : Word J) :
    usage f k x (u++v) = (usage f k x u ^^ usage f k (walk f x u) v) := by
  induction u generalizing x with
  | nil => simp [walk,usage]
  | cons d u h => simp only [List.cons_append,usage,walk,h,Bool.xor_assoc]

theorem usage_inverse (f : J → X ≃ X) (k : J × X) (x : X) (u : Word J) :
    usage f k (walk f x u) (inverse u) = usage f k x u := by
  induction u generalizing x with
  | nil => rfl
  | cons d u h =>
    change usage f k (walk f (step f x d) u) (inverse u ++ [flip d])=_
    rw [usage_append,h,walk_inverse]
    simp [usage,edgeKey_flip,Bool.xor_comm]

/-- Allowed changes of actual based words: erase a backtrack after an
arbitrary prefix, cyclically rotate with its **moved** basepoint, or
reverse a closed walk. The symmetric transitive closure also permits
expansions. These moves never identify merely equal owner labels at
different physical places. -/
inductive BasedRewrite (f : J → X ≃ X) : X × Word J → X × Word J → Prop where
  | erase (x : X) (u v : Word J) (d : Dart J) :
      BasedRewrite f (x,u ++ d :: flip d :: v) (x,u++v)
  | rotate (x : X) (u v : Word J) (hc : walk f x (u++v)=x) :
      BasedRewrite f (x,u++v) (walk f x u,v++u)
  | reverse (x : X) (u : Word J) (hc : walk f x u=x) :
      BasedRewrite f (x,u) (x,inverse u)

theorem based_usage_invariant (f : J → X ≃ X) (k : J × X) {p q : X × Word J}
    (h : Relation.EqvGen (BasedRewrite f) p q) :
    usage f k p.1 p.2 = usage f k q.1 q.2 := by
  induction h with
  | rel p q h =>
    cases h with
    | erase x u v d =>
      simp only [usage_append,usage,edgeKey_flip,step_flip,← Bool.xor_assoc,Bool.xor_self,
        Bool.false_xor]
    | rotate x u v hc =>
      rw [walk_append] at hc
      simp only [usage_append,hc]
      exact Bool.xor_comm _ _
    | reverse x u hc => simpa only [hc] using (usage_inverse f k x u).symm
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

/-- A disk word actually aligned to the empty word has no odd physical
endpoint edge. -/
theorem disk_zero_gap (f : J → X ≃ X) {x p : X} {w : Word J}
    (h : Relation.EqvGen (BasedRewrite f) (x,w) (p,[])) :
    ∀ k : J × X, usage f k x w=false := fun k => based_usage_invariant f k h

/-- The actual annulus comparison: reduced representatives may start
at different physical coordinates. If the common core is empty, or
its affine evaluation has at most one fixed point, every real edge
has the same parity on the two actual boundary walks. -/
theorem annulus_zero_gap (f : J → X ≃ X) {x y p q : X} {u v c : Word J}
    (hu : Relation.EqvGen (BasedRewrite f) (x,u) (p,c))
    (hv : Relation.EqvGen (BasedRewrite f) (y,v) (q,c))
    (hp : walk f p c=p) (hq : walk f q c=q)
    (h : c=[] ∨ ∀ z t, walk f z c=z → walk f t c=t → z=t) :
    ∀ k : J × X, usage f k x u=usage f k y v := by
  intro k
  have hp' := based_usage_invariant f k hu
  have hq' := based_usage_invariant f k hv
  apply hp'.trans
  apply Eq.trans _ hq'.symm
  rcases h with rfl | hh
  · rfl
  · rw [hh p q hp hq]

end CurvedJ3.PhysicalGap
#print axioms CurvedJ3.PhysicalGap.disk_zero_gap
#print axioms CurvedJ3.PhysicalGap.annulus_zero_gap
