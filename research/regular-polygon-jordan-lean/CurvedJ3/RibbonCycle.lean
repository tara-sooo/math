import CurvedJ3.RibbonEuler

/-! A surviving whole horizontal circle contributes a genuinely positive
cycle rank, including if it is represented by one loop or by two parallel
physical edges. The circle is given by its traversed physical edge labels,
not by a previously certified rank. -/
namespace CurvedJ3.RibbonCycle
open RibbonIncidence
variable {B V : Type*}

/-- Individual physical, unoriented edges traced by a path in order. -/
inductive Walk (l r : B → V) : List B → V → V → Prop where
  | nil (v) : Walk l r [] v v
  | pos (b) {bs v} (rest : Walk l r bs (r b) v) : Walk l r (b::bs) (l b) v
  | neg (b) {bs v} (rest : Walk l r bs (l b) v) : Walk l r (b::bs) (r b) v

lemma Walk.carries {l r : B → V} {S : V → Bool} {bs x y} (w : Walk l r bs x y)
    (stable : ∀ b∈bs, S (l b)=S (r b)) : S x=S y := by
  induction w with
  | nil => rfl
  | pos b _ ih => exact (stable b (by simp)).trans (ih (fun a ha => stable a (by simp [ha])))
  | neg b _ ih => exact (stable b (by simp)).symm.trans (ih (fun a ha => stable a (by simp [ha])))

/-- Traverse a closed circle once: after its first labeled edge `b`, the
remaining labels connect the two ends without using `b`. A connected graph
carrying this actual traversal has positive first graph rank. -/
theorem rank_positive_of_circle [Finite B] [Finite V] (l r : B → V)
    (conn : (graph l r).Connected) (b : B) (bs : List B) (fresh : b∉bs)
    (circle : Walk l r bs (r b) (l b)) : 0 < Nat.card B+1-Nat.card V := by
  have low := conn.card_vert_le_card_edgeSet_add_one
  have high := edge_card_le l r
  by_contra hn
  have he : Nat.card B+1=Nat.card V := by omega
  obtain ⟨S,sep,other⟩ := cuts_of_euler l r conn he b
  exact sep (circle.carries (S:=S) (fun a ha => other a (fun e => fresh (e ▸ ha)))).symm

end CurvedJ3.RibbonCycle
