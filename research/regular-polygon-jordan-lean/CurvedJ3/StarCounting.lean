import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Local incidence counts from both sides of the same actual finite star.
These lemmas count unsigned halfedges and therefore admit tangencies and
independent reversals of individual frontier arcs. -/
namespace CurvedJ3.StarCounting

/-- A finite incidence table with two faces on every genuine arm and two
genuine arms for each incident Jordan face has equal arm and face counts. -/
theorem local_degree {E J : Type*} (edges : Finset E) (faces : Finset J)
    (rel : E → J → Prop) [DecidableRel rel]
    (byEdge : ∀ e∈edges, (faces.filter (rel e)).card=2)
    (byFace : ∀ f∈faces, (edges.filter (fun e => rel e f)).card=2) : edges.card=faces.card := by
  classical
  have a : (∑ e∈edges, ∑ f∈faces, if rel e f then (1:ℕ) else 0)=edges.card*2 := by
    simp only [Finset.sum_boole]
    calc _ = ∑ _e∈edges, (2:ℕ) := Finset.sum_congr rfl byEdge
         _ = _ := by simp
  have b : (∑ f∈faces, ∑ e∈edges, if rel e f then (1:ℕ) else 0)=faces.card*2 := by
    simp only [Finset.sum_boole]
    calc _ = ∑ _f∈faces, (2:ℕ) := Finset.sum_congr rfl byFace
         _ = _ := by simp
  rw [Finset.sum_comm] at a
  omega

lemma filter_two {F : Type*} [Fintype F] [DecidableEq F] (A : F → Prop) [DecidablePred A]
    (a b : F) (ne : a≠b) (exactly : ∀ f, A f ↔ f=a ∨ f=b) :
    (Finset.univ.filter A).card=2 := by
  have h : Finset.univ.filter A = {a,b} := by ext f; simp [exactly]
  rw [h,Finset.card_pair ne]

end CurvedJ3.StarCounting
