import CurvedJ3.GapPrimitives
import CurvedJ3.GapGeometry
import Mathlib.Data.List.Induction

namespace CurvedJ3.GapMasks
open AuditGap GapMachine GapGeometry

def bit (g : Array Nat) (i j : Nat) : Prop := (atN g i).testBit j=true

theorem mask_bit (i j : Nat) : (mask i).testBit j = decide (i=j) := by
  simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow]

private theorem bit_single (g : Array Nat) (i j x y : Nat) (hi : i<g.size) :
    bit (addAdj g i j) x y ↔ bit g x y ∨ (x=i ∧ y=j) := by
  by_cases h : x=i
  · subst x; simp [bit,atN,addAdj,Array.getElem?_modify,hi,mask_bit,Array.getElem_modify_self]; grind only
  · simp [bit,atN,addAdj,Array.getElem?_modify,h,Ne.symm h]

@[simp] theorem put_size (g : Array Nat) (i j : Nat) : (put g i j).size=g.size := by simp [put,addAdj]
@[simp] theorem color_size (L : Layout) (g : Array Nat) (i j : Nat) : (putColor L g i j).size=g.size := by
  unfold putColor; split <;> simp

def swapEdge (i j x y : Nat) := (x=i ∧ y=j) ∨ (x=j ∧ y=i)

theorem bit_put (g : Array Nat) (i j x y : Nat) (hi : i<g.size) (hj : j<g.size) :
    bit (put g i j) x y ↔ bit g x y ∨ swapEdge i j x y := by
  rw [put,bit_single _ _ _ _ _ (by simpa [addAdj] using hj),bit_single _ _ _ _ _ hi]; unfold swapEdge; tauto

theorem bit_color (L : Layout) (g : Array Nat) (i j x y : Nat) (hi : i<g.size) (hj : j<g.size) :
    bit (putColor L g i j) x y ↔ bit g x y ∨ (col L i=col L j ∧ swapEdge i j x y) := by
  by_cases h : col L i=col L j <;> simp [putColor,h,bit_put _ _ _ _ _ hi hj]

/-- The supergraph accepts either endpoint order but only equal cell colors. -/
def allowed (L : Layout) (p : Nat×Nat) (x y : Nat) : Prop :=
  (col L p.1=col L p.2 ∧ swapEdge p.1 p.2 x y) ∨
  (col L p.1=col L (nx L p.2) ∧ swapEdge p.1 (nx L p.2) x y) ∨
  (col L (nx L p.1)=col L p.2 ∧ swapEdge (nx L p.1) p.2 x y) ∨
  (col L (nx L p.1)=col L (nx L p.2) ∧ swapEdge (nx L p.1) (nx L p.2) x y)

structure ValidPair (L : Layout) (p : Nat×Nat) : Prop where
  a : p.1<L.k
  b : p.2<L.k
  sa : nx L p.1<L.k
  sb : nx L p.2<L.k
  ra₀ : 1≤row L p.1
  rb₀ : 1≤row L p.2
  ra : row L p.1≤L.k
  rb : row L p.2≤L.k

structure Correct (L : Layout) (ps : List (Nat×Nat)) (s : State) : Prop where
  cg : s.2.1.size=L.k
  cr : s.2.2.size=L.k+1
  cross : s.1=true ↔ ∃ p∈ps, (p.1<L.l) ≠ (p.2<L.l)
  graph : ∀ x y, bit s.2.1 x y ↔ ∃ p∈ps, allowed L p x y
  rows : ∀ x y, bit s.2.2 x y ↔ meets (row L) ps x y

private theorem zero_bit (n i j : Nat) : ¬bit (Array.replicate n 0) i j := by
  simp [bit,atN,Array.getElem?_replicate]; split <;> simp_all

private theorem start_correct (L : Layout) : Correct L [] (start L) := by
  constructor
  · simp [start]
  · simp [start]
  · simp [start]
  · simp [start,zero_bit]
  · simp [start,zero_bit,meets]

private theorem tick_correct {L : Layout} {ps} {s : State} {p : Nat×Nat}
    (h : Correct L ps s) (v : ValidPair L p) : Correct L (ps++[p]) (tick L s p) := by
  constructor
  · simpa [tick] using h.cg
  · simpa [tick] using h.cr
  · simp only [tick,List.mem_append,List.mem_singleton,exists_prop]
    have hh:=h.cross
    by_cases h₁:p.1<L.l <;> by_cases h₂:p.2<L.l <;> simp [h₁,h₂] <;> grind
  · intro x y
    have h₁ : p.1<s.2.1.size := h.cg ▸ v.a
    have h₂ : p.2<s.2.1.size := h.cg ▸ v.b
    have h₃ : nx L p.1<s.2.1.size := h.cg ▸ v.sa
    have h₄ : nx L p.2<s.2.1.size := h.cg ▸ v.sb
    have join : (∃ q∈ps++[p],allowed L q x y) ↔ (∃ q∈ps,allowed L q x y) ∨ allowed L p x y := by
      constructor
      · rintro ⟨q,hq,ha⟩
        rcases List.mem_append.mp hq with hq|hq
        · exact Or.inl ⟨q,hq,ha⟩
        · have e := List.mem_singleton.mp hq; exact Or.inr (e ▸ ha)
      · rintro (⟨q,hq,ha⟩|hp)
        · exact ⟨q,by simp [hq],ha⟩
        · exact ⟨p,by simp,hp⟩
    rw [join,←h.graph]
    dsimp only [tick]
    rw [bit_color _ _ _ _ _ _ (by simpa using h₃) (by simpa using h₄),
      bit_color _ _ _ _ _ _ (by simpa using h₃) (by simpa using h₂),
      bit_color _ _ _ _ _ _ (by simpa using h₁) (by simpa using h₄),
      bit_color _ _ _ _ _ _ h₁ h₂]
    unfold allowed; tauto
  · intro x y
    simp only [tick,bit_put _ _ _ _ _ (by rw [h.cr]; exact Nat.lt_succ_of_le v.ra) (by rw [h.cr]; exact Nat.lt_succ_of_le v.rb),h.rows,meets,swapEdge,List.mem_append,List.mem_singleton,Prod.mk.injEq]
    grind

theorem build_correct (L : Layout) (ps : List (Nat×Nat)) (v : ∀ p∈ps, ValidPair L p) :
    Correct L ps (build L ps) := by
  induction ps using List.reverseRecOn with
  | nil => exact start_correct _
  | append_singleton ps p ih =>
    have z := tick_correct (ih (fun q hq => v q (by simp [hq]))) (v p (by simp))
    simpa [build] using z
end CurvedJ3.GapMasks
