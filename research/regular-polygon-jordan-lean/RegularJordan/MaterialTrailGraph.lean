import RegularJordan.MaterialTrail
import RegularJordan.ActualIncidenceGraph
/-! Projection of a proof-relevant physical itinerary, with simultaneous
checks of the *numbered edge* and the *actual labeled source fiber*. A
backward motion is always queried at its preimage, not its target. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Graph
open CurvedDudeney RegularPolygonJordan Set Relation Incidence
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : Dynamics.System D}
def edgeWeight {p : Pieces d} (e : Edge p) (c : State d) : ℤ := if c.slot=e.val then 1 else 0
def fiberWeight (i : Fin 3) (z : Plane) (c : State d) : ℤ :=
  if c.slot.1=i ∧ c.intrinsic=z then 1 else 0

private theorem change_vertex {p : Pieces d} {v w t : Vertex p} (eq : w=t)
    (l : Path p v w) (x : Plane) : ∃ m : Path p v t,
      m.place owner D.motion x=l.place owner D.motion x ∧
      (∀ k,m.hits k=l.hits k) ∧
      ∀ i z,m.uses owner D.motion i z x=l.uses owner D.motion i z x := by
  subst t; exact ⟨l,rfl,fun _ => rfl,fun _ _=>rfl⟩

/-- All counters are carried together by the same chosen walk. -/
theorem physical_census {p : Pieces d} {a c : State d} (ha : linked p a.slot) (w : Trail d a c) :
    ∃ l : Path p (whereAt p a ha) (whereAt p c (walk_stays ha w.legal)),
      l.place owner D.motion (position d a)=position d c ∧
      (∀ k,l.hits k=w.tally (edgeWeight k)) ∧
      ∀ i z,l.uses owner D.motion i z (position d a)=w.tally (fiberWeight i z) := by
  induction w with
  | nil => exact ⟨Walk.nil _,rfl,fun _ => rfl,fun _ _ => rfl⟩
  | @contact u v w eq ih =>
    obtain ⟨l,where_,hits,uses⟩ := ih
    let cu := walk_stays ha w.legal
    let cv := extend (a:=u) (c:=v) cu eq
    obtain ⟨m,mpos,mhits,muses⟩ :=
      change_vertex (contact cu cv (congrArg Prod.fst eq) (congrArg Prod.snd eq)) l (position d a)
    exact ⟨m,mpos.trans (where_.trans (congrArg Prod.snd eq)),fun k => (mhits k).trans (hits k),
      fun i z => (muses i z).trans (uses i z)⟩
  | @vert c w ih =>
    obtain ⟨l,where_,hits,uses⟩ := ih
    obtain ⟨b,q,x,hx⟩ := c
    let k : Edge p := ⟨q,walk_stays ha w.legal⟩
    have equal (e : Edge p) : (k=e) ↔ q=e.val := Subtype.ext_iff
    cases b
    · refine ⟨@Walk.forward (Vertex p) (Edge p) (src p) (dst p) _ k l,
        congrArg (D.motion q.1) where_,?_,?_⟩
      · intro e
        change (if k=e then 1 else 0) + l.hits e =
          w.tally (edgeWeight e) + (if q=e.val then 1 else 0)
        simp only [equal, hits, add_comm]
      · intro i z
        change l.place owner D.motion (position d a)=x at where_
        change (if q.1=i ∧ l.place owner D.motion (position d a)=z then 1 else 0) +
          l.uses owner D.motion i z (position d a) =
          w.tally (fiberWeight i z) + (if q.1=i ∧ x=z then 1 else 0)
        rw [where_, uses, add_comm]
    · refine ⟨@Walk.back (Vertex p) (Edge p) (src p) (dst p) _ k l,
        (congrArg (D.motion q.1).symm where_).trans ((D.motion q.1).symm_apply_apply x),?_,?_⟩
      · intro e
        change (if k=e then 1 else 0) + l.hits e =
          w.tally (edgeWeight e) + (if q=e.val then 1 else 0)
        simp only [equal, hits, add_comm]
      · intro i z
        change l.place owner D.motion (position d a)=D.motion q.1 x at where_
        change (if q.1=i ∧ (D.motion q.1).symm (l.place owner D.motion (position d a))=z
          then 1 else 0) + l.uses owner D.motion i z (position d a) =
          w.tally (fiberWeight i z) + (if q.1=i ∧ x=z then 1 else 0)
        rw [where_, IsometryEquiv.symm_apply_apply, uses, add_comm]

#print axioms physical_census
end RegularJordan.ActualSlots.Graph
