import RegularJordan.ActualCapCoverage
import RegularJordan.PhysicalEuler

/-! # Each gap in a residual component has precisely two actual outer cuts

The host rim itself is cut at the actual closed middle endpoints. Taking a
connected complementary arc keeps its two endpoints in one component of
the residual geometry. The bijection remembers the physical point, not
just the two cardinalities.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function MiddleSlots
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

theorem rim_jordan (d : System D) (b : Bool) : IsJordanCurve (rim d b) :=
  (Alpha.jordanPieceTopology _ ((partition D b).jordan_of_convex (d.convex b))).2.2.2.2

def division (d : System D) (b : Bool) (h : Nonempty (Port d b)) :
    CutOwner (rim d b) (mid (d := d) (b := b)) l r := by
  letI := h
  obtain ⟨arcs,ne,sub,apart⟩ := CapPort.family d b
  exact Classical.choice (cut_owner (rim_jordan d b) _ _ _ arcs ne sub apart)

/-- There are no fictitious gaps or cutpoints on an untouched cap.
For polygonal hosts, the existence of ports is proved separately from
the positive physical sides and the finiteness of exceptional states. -/
def Gap0 (d : System D) (b : Bool) := Σ h : PLift (Nonempty (Port d b)), (division d b h.down).Live
instance gapsFinite (d : System D) (b : Bool) : Finite (Gap0 d b) := by
  unfold Gap0
  infer_instance

def arc (g : Gap0 d b) : Arc := (division d b g.1.down).edge g.2.val
theorem arc_sub (g : Gap0 d b) : (arc g).carrier ⊆ residual d b := by
  obtain ⟨arcs,_,_,apart⟩ := CapPort.family d b
  have h := (division d b g.1.down).live_union arcs apart
  exact (subset_iUnion (fun v : (division d b g.1.down).Live => ((division d b g.1.down).edge v.1).carrier) g.2).trans h.le
theorem arc_ends (g : Gap0 d b) : (arc g).start ∈ marked d b ∧ (arc g).finish ∈ marked d b :=
  (division d b g.1.down).ends g.2.val
theorem no_trim_inside (g : Gap0 d b) : Disjoint (Beta.arcOpen (arc g)) (marked d b) :=
  (division d b g.1.down).trim g.2.val

theorem at_mark {x : Plane} (hx : x ∈ marked d b) : ∃! g : Gap0 d b, x ∈ (arc g).carrier := by
  obtain ⟨z,_⟩ := marks_spec.mp hx
  let h : Nonempty (Port d b) := ⟨z⟩
  obtain ⟨v,hv,uv⟩ := (division d b h).survivor x hx
  refine ⟨⟨⟨h⟩,v⟩,hv,?_⟩
  rintro ⟨⟨h'⟩,w⟩ hw
  have e : w=v := uv w hw
  cases e
  rfl

theorem exact_arc_end (g : Gap0 d b) {x : Plane} (hx : x ∈ (arc g).carrier) :
    x ∈ marked d b ↔ x=(arc g).start ∨ x=(arc g).finish :=
  (division d b g.1.down).marked_iff g.2 hx

theorem mark_occ {x : Plane} :
    x ∈ marked d b ↔ x ∈ rim d b ∧ ∃ a : Flags.Occ d b, Flags.pos a=x := by
  constructor
  · intro hm
    obtain ⟨z,hz⟩ := marks_spec.mp hm
    have make (e : Bool) (he : x=CapPort.point z.1 (Flags.time z.1.1 e)) :
        x ∈ rim d b ∧ ∃ a : Flags.Occ d b, Flags.pos a=x := by
      let t := Flags.time z.1.1 e
      obtain ⟨u,_,hb,hp,_,j,hj⟩ := CapPort.state z.1 (Flags.inside _ e)
      have eq : u.1.2.2 = x := hp.trans he.symm
      have fr := CapPort.in_rim z.1 (Flags.inside _ e)
      refine ⟨by rw [he]; exact (congrArg (fun k => rim d k) z.2).le fr,?_⟩
      exact ⟨⟨u,hb.trans z.2,⟨(⟨z.1.1,j⟩,e),hj.symm⟩⟩,eq⟩
    exact hz.elim (make false) (make true)
  · rintro ⟨hr,a,eq⟩
    obtain ⟨⟨v,e⟩,hv⟩ := a.2.2
    have hu : a.1 ∈ exterior d := by
      change Flags.pos a ∈ frontier (Dynamics.host X Y a.1.1.1)
      rw [a.2.1,eq]; exact hr
    have hc : v.1.crosses (Flags.time v.1 e) a.1 := ⟨v.2,hv.symm⟩
    obtain ⟨f,hf,hp⟩ := CapPort.only_ends v.1 (Flags.inside _ e) hu hc
    let z : Port d b := ⟨(v.1,f),hf.trans a.2.1⟩
    refine marks_spec.mpr ⟨z,?_⟩
    have he : CapPort.point z.1 (Flags.time v.1 e) = x := hp.trans eq
    cases e
    · exact Or.inl he.symm
    · exact Or.inr he.symm

/-- A cap trim mark in the component is, literally, the position of one
of its genuine numbered rectangle ends. -/
theorem mark_in_component (p : Pieces d) {x : Plane} :
    x ∈ range (Rect.coord p b) ∧ x ∈ rim d b ↔ x ∈ marked d b ∧ contains p (b,x) := by
  constructor
  · rintro ⟨⟨a,rfl⟩,hr⟩
    refine ⟨mark_occ.mpr ⟨hr,Rect.read p b a,Rect.read_pos p b a⟩,?_⟩
    exact ⟨Rect.point b (Rect.full p a),a.1.2,rfl⟩
  · rintro ⟨hm,a,ha,ea⟩
    obtain ⟨hr,v,ev⟩ := mark_occ.mp hm
    let c := (Rect.occurrences d b).symm v
    have hc : Rect.occurrences d b c = v := (Rect.occurrences d b).apply_symm_apply v
    have ex : position d (Rect.point b c) = x := by rw [← Rect.exact_pos,hc,ev]
    have es : site (Rect.point b c) = (b,x) := Prod.ext rfl ex
    have hl : linked p c.1.1 := extend (a := a) (c := Rect.point b c) ha (ea.trans es.symm)
    exact ⟨⟨(⟨c.1,hl⟩,c.2),ex⟩,hr⟩

abbrev Gaps (p : Pieces d) (b : Bool) := {g : Gap0 d b // ∃ x ∈ (arc g).carrier, contains p (b,x)}

theorem gap_contains (p : Pieces d) (g : Gaps p b) {y : Plane} (hy : y ∈ (arc g.1).carrier) :
    contains p (b,y) := by
  obtain ⟨x,hx,hp⟩ := g.2
  exact linked_at (Alpha.arc_upstream (arc g.1)).isArc.isConnected.isPreconnected (arc_sub g.1) hx hp y hy

def flag (g : Gap0 d b) (e : Bool) := if e then (arc g).finish else (arc g).start
theorem flag_mem (g : Gap0 d b) (e : Bool) : flag g e ∈ (arc g).carrier ∧ flag g e ∈ marked d b := by
  cases e
  · exact ⟨Alpha.arc_start_mem _,(arc_ends g).1⟩
  · exact ⟨Alpha.arc_finish_mem _,(arc_ends g).2⟩

def readGap (p : Pieces d) (b : Bool) (z : Gaps p b × Bool) : Rect.Rim p b := by
  have hm := flag_mem z.1.1 z.2
  have h := (mark_in_component p).mpr ⟨hm.2,gap_contains p z.1 hm.1⟩
  exact ⟨⟨flag z.1.1 z.2,h.1⟩,h.2⟩

theorem gap_bijective (p : Pieces d) (b : Bool) : Bijective (readGap p b) := by
  constructor
  · rintro ⟨g,u⟩ ⟨k,v⟩ h
    have e : flag g.1 u = flag k.1 v := congrArg (fun a : Rect.Rim p b => a.1.1) h
    have hu := flag_mem g.val u
    have hv := flag_mem k.val v
    have same := (at_mark hu.2).unique hu.1 (e ▸ hv.1)
    have eq : g = k := Subtype.ext same
    subst k
    cases u <;> cases v
    · rfl
    · exact (Alpha.arc_start_ne_finish _ e).elim
    · exact (Alpha.arc_start_ne_finish _ e.symm).elim
    · rfl
  · intro x
    obtain ⟨hm,hp⟩ := (mark_in_component p).mp ⟨x.1.2,x.2⟩
    obtain ⟨g,hg,_⟩ := at_mark hm
    let a : Gaps p b := ⟨g,x.1.1,hg,hp⟩
    rcases (exact_arc_end g hg).mp hm with h|h
    · exact ⟨(a,false),Subtype.ext (Subtype.ext h.symm)⟩
    · exact ⟨(a,true),Subtype.ext (Subtype.ext h.symm)⟩

def gapEnds (p : Pieces d) (b : Bool) : Rect.Rim p b ≃ Gaps p b × Bool :=
  (Equiv.ofBijective _ (gap_bijective p b)).symm

theorem gapEnds_position (p : Pieces d) (b : Bool) (x : Rect.Rim p b) :
    flag (gapEnds p b x).1.1 (gapEnds p b x).2 = x.1.1 := by
  exact congrArg (fun a : Rect.Rim p b => a.1.1) ((gapEnds p b).symm_apply_apply x)

theorem twice_gaps (p : Pieces d) (b : Bool) : Nat.card (Rect.Rim p b) = 2 * Nat.card (Gaps p b) := by
  rw [Nat.card_congr (gapEnds p b)]
  letI := Fintype.ofFinite (Gaps p b)
  simp [Nat.card_eq_fintype_card,Nat.mul_comm]

#print axioms gapEnds
#print axioms gapEnds_position
#print axioms gap_contains
#print axioms twice_gaps
end RegularJordan.ActualSlots.Cap
