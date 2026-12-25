import CurvedJ3.RibbonTree

/-! The actual boundary edge relation, constructed rather than stipulated.
The only choices are genuinely local twists of individual rectangles, and
all choices are allowed. Passage may be in either direction.
-/
namespace CurvedJ3.RibbonWalk
open RibbonCut RibbonTree
variable {F B V : Type*} (D : Diagram F B V) (flip : B → Bool)

inductive Forward : F → F → Prop where
  | free (f) (h : f ∉ Set.range D.port) : Forward f (D.rot f)
  | first (b) : Forward (D.start b false) (if flip b then D.rot (D.start b true) else D.start b true)
  | second (b) : Forward (D.rot (D.start b false)) (if flip b then D.start b true else D.rot (D.start b true))

def Step (x y : F) := Forward D flip x y ∨ Forward D flip y x
abbrev Path := Relation.ReflTransGen (Step D flip)

def components : Setoid F where
  r := Path D flip
  iseqv := ⟨fun _ => .refl, fun h => by
    induction h with
    | refl => exact .refl
    | tail _ s ih => exact Relation.ReflTransGen.head (Or.symm s) ih,
    fun h k => h.trans k⟩

lemma sides : Sides D (components D flip) := by
  constructor
  · intro f h; exact Relation.ReflTransGen.single (Or.inl (Forward.free (D:=D) (flip:=flip) f h))
  · intro b
    change (Path D flip (D.start b false) (D.start b true) ∧
      Path D flip (D.rot (D.start b false)) (D.rot (D.start b true))) ∨
      (Path D flip (D.start b false) (D.rot (D.start b true)) ∧
      Path D flip (D.rot (D.start b false)) (D.start b true))
    have a : Path D flip (D.start b false) (if flip b then D.rot (D.start b true) else D.start b true) := @Relation.ReflTransGen.single F (Step D flip) _ _ (Or.inl (Forward.first (D:=D) (flip:=flip) b))
    have t : Path D flip (D.rot (D.start b false)) (if flip b then D.start b true else D.rot (D.start b true)) := @Relation.ReflTransGen.single F (Step D flip) _ _ (Or.inl (Forward.second (D:=D) (flip:=flip) b))
    cases hb : flip b
    · exact Or.inl ⟨by simpa [hb] using a,by simpa [hb] using t⟩
    · exact Or.inr ⟨by simpa [hb] using a,by simpa [hb] using t⟩

/-- Given arbitrary rectangular twists, an actual walk of free arcs and
actual strip sides joins every pair of flags of the Euler-one ribbon. -/
theorem actual_boundary_path [Fintype F] [Fintype B] [Finite V] (localC : LocalCycles D)
    (conn : (incidence D).Connected) (euler : Nat.card B+1=Nat.card V) (x y : F) :
    Path D flip x y := one_boundary D (components D flip) (sides D flip) localC conn euler x y

end CurvedJ3.RibbonWalk
