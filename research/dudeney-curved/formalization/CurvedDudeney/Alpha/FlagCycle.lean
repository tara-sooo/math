import CurvedDudeney.Alpha.OuterLink

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set

abbrev IncidentFace (D : Three) (c : Placement) (x : Plane) :=
  {f : LinkFace // linkFaceIncident D c x f}

abbrev FaceFlag (D : Three) (c : Placement) (x : Plane) :=
  IncidentFace D c x × Bool

abbrev FaceGerms (D : Three) (c : Placement) (x : Plane) :=
  (f : IncidentFace D c x) → JordanBoundaryPair (linkFaceBoundary D c f.val) x

def flagArc {D : Three} {c : Placement} {x : Plane}
    (G : FaceGerms D c x) (f : FaceFlag D c x) : Arc :=
  if f.2 then (G f.1).outgoing else (G f.1).incoming

theorem flagArc_start {D : Three} {c : Placement} {x : Plane}
    (G : FaceGerms D c x) (f : FaceFlag D c x) : (flagArc G f).start = x := by
  rcases f with ⟨f,b⟩
  cases b
  · exact (G f).incomingStart
  · exact (G f).outgoingStart

theorem flagArc_boundary {D : Three} {c : Placement} {x : Plane}
    (G : FaceGerms D c x) (f : FaceFlag D c x) :
    (flagArc G f).carrier ⊆ linkFaceBoundary D c f.1.val := by
  rcases f with ⟨f,b⟩
  cases b
  · exact (G f).incomingBoundary
  · exact (G f).outgoingBoundary

theorem same_face_same_flag {D : Three} {c : Placement} {x : Plane}
    (G : FaceGerms D c x) {a b : FaceFlag D c x}
    (hface : a.1 = b.1) (h : SameGermAt x (flagArc G a) (flagArc G b)) :
    a = b := by
  rcases a with ⟨f,u⟩
  rcases b with ⟨g,v⟩
  change f = g at hface
  subst g
  cases u <;> cases v
  · rfl
  · exact (jordanBoundaryPair_distinct (G f) h).elim
  · exact (jordanBoundaryPair_distinct (G f) (sameGermAt_symm h)).elim
  · rfl

/-- Each flag has exactly one partner flag on a distinct face. The
partner is a flag, not just a face, so parallel seam branches survive. -/
theorem flag_partner_existsUnique {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c))
    (G : FaceGerms D c x) (a : FaceFlag D c x) :
    ∃! b : FaceFlag D c x, b.1 ≠ a.1 ∧
      SameGermAt x (flagArc G a) (flagArc G b) := by
  obtain ⟨g,hg,hgi,hm⟩ :=
    faceGerm_partner T (flagArc G a) (flagArc_start G a) (flagArc_boundary G a)
  let bface : IncidentFace D c x := ⟨g,hgi⟩
  have hbne : bface ≠ a.1 := fun he => hg (congrArg Subtype.val he)
  have unique (b d : FaceFlag D c x)
      (hb : b.1 ≠ a.1 ∧ SameGermAt x (flagArc G a) (flagArc G b))
      (hd : d.1 ≠ a.1 ∧ SameGermAt x (flagArc G a) (flagArc G d)) : b = d := by
    by_cases he : b.1 = d.1
    · exact same_face_same_flag G he (sameGermAt_trans (sameGermAt_symm hb.2) hd.2)
    · obtain ⟨ρ,hρ,hb'⟩ := hb.2
      obtain ⟨tau,htau,hd'⟩ := hd.2
      exfalso
      apply local_face_germ_at_most_two T (flagArc G a) (flagArc_start G a)
        (fun he' => hb.1 (Subtype.ext he'.symm))
        (fun he' => hd.1 (Subtype.ext he'.symm))
        (fun he' => he (Subtype.ext he')) (lt_min hρ htau)
      · exact inter_subset_left.trans (flagArc_boundary G a)
      · rintro y ⟨hy,hyb⟩
        exact flagArc_boundary G b (hb'.le ⟨hy,Metric.ball_subset_ball (min_le_left _ _) hyb⟩).1
      · rintro y ⟨hy,hyb⟩
        exact flagArc_boundary G d (hd'.le ⟨hy,Metric.ball_subset_ball (min_le_right _ _) hyb⟩).1
  rcases hm (G bface) with h | h
  · refine ⟨(bface,false),⟨hbne,h⟩,?_⟩
    intro d hd
    exact unique d (bface,false) hd ⟨hbne,h⟩
  · refine ⟨(bface,true),⟨hbne,h⟩,?_⟩
    intro d hd
    exact unique d (bface,true) hd ⟨hbne,h⟩

/-- Each face contributes two different flags; each branch pairs two
flags of different faces. No simple-graph quotient is taken. -/
structure ActualFlagLink (D : Three) (c : Placement) (x : Plane) where
  germs : FaceGerms D c x
  partner : FaceFlag D c x → FaceFlag D c x
  otherFace : ∀ a, (partner a).1 ≠ a.1
  matching : ∀ a, SameGermAt x (flagArc germs a) (flagArc germs (partner a))
  exactPartner : ∀ a b, b.1 ≠ a.1 →
    SameGermAt x (flagArc germs a) (flagArc germs b) → b = partner a
  involutive : Function.Involutive partner

theorem actualFlagLink_exists {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c)) :
    Nonempty (ActualFlagLink D c x) := by
  classical
  let G : FaceGerms D c x := fun f => Classical.choice (linkFace_pair_exists f.property)
  have h (a : FaceFlag D c x) := flag_partner_existsUnique T G a
  let partner (a : FaceFlag D c x) := Classical.choose (h a)
  have hP (a : FaceFlag D c x) :
      (partner a).1 ≠ a.1 ∧ SameGermAt x (flagArc G a) (flagArc G (partner a)) :=
    (Classical.choose_spec (h a)).1
  have hU (a b : FaceFlag D c x) (hb : b.1 ≠ a.1)
      (hm : SameGermAt x (flagArc G a) (flagArc G b)) : b = partner a :=
    (Classical.choose_spec (h a)).2 b ⟨hb,hm⟩
  refine ⟨⟨G,partner,fun a => (hP a).1,fun a => (hP a).2,hU,?_⟩⟩
  intro a
  exact (hU (partner a) a (fun he => (hP a).1 he.symm)
    (sameGermAt_symm (hP a).2)).symm

/-- Any face germ, even an outer germ, is represented by an actual
owner's compact boundary germ. -/
theorem faceGerm_owner_rep {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c)) {f : LinkFace}
    (a : Arc) (ha : a.start = x) (hB : a.carrier ⊆ linkFaceBoundary D c f) :
    ∃ (i : Fin 3) (b : Arc), b.start = x ∧
      b.carrier ⊆ frontier (D.placed c i) ∧ SameGermAt x a b := by
  cases f with
  | none =>
    obtain ⟨i,hi,δ,hδ,hs⟩ := outerGerm_owner T a ha hB
    obtain ⟨G⟩ := boundaryGerms_exists hi
    rcases sameGerm_of_local_boundary G a ha ⟨δ,hδ,hs⟩ with h | h
    · exact ⟨i,G.incoming,G.incomingStart,G.incomingBoundary,h⟩
    · exact ⟨i,G.outgoing,G.outgoingStart,G.outgoingBoundary,h⟩
  | some i =>
    exact ⟨i,a,ha,hB,1,by norm_num,rfl⟩

theorem faceGerms_equal_or_disjoint {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c)) {f g : LinkFace} {a b : Arc}
    (ha : a.start = x) (hb : b.start = x)
    (hA : a.carrier ⊆ linkFaceBoundary D c f)
    (hB : b.carrier ⊆ linkFaceBoundary D c g) :
    SameGermAt x a b ∨ GermDisjointAt x a b := by
  obtain ⟨i,u,hu,huB,hau⟩ := faceGerm_owner_rep T a ha hA
  obtain ⟨j,v,hv,hvB,hbv⟩ := faceGerm_owner_rep T b hb hB
  rcases actualGerms_equal_or_disjoint T hu hv huB hvB with he | hd
  · exact Or.inl (sameGermAt_trans hau (sameGermAt_trans he (sameGermAt_symm hbv)))
  · exact Or.inr (germDisjointAt_congr hau hbv hd)

theorem face_arc_contact_sameGerm {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c)) {f g : LinkFace} {a b : Arc}
    (ha : a.start = x) (hb : b.start = x)
    (hA : a.carrier ⊆ linkFaceBoundary D c f)
    (hB : b.carrier ⊆ linkFaceBoundary D c g)
    (h : LocalContactAt x a.carrier b.carrier) : SameGermAt x a b := by
  rcases faceGerms_equal_or_disjoint T ha hb hA hB with he | ⟨δ,hδ,hd⟩
  · exact he
  · obtain ⟨y,hy,hyD⟩ := Metric.mem_closure_iff.mp h δ hδ
    have hyb : y ∈ Metric.ball x δ := Metric.mem_ball.mpr (by rwa [dist_comm])
    exact (hy.2 (hd y hyb hy.1.1 hy.1.2)).elim

theorem common_face_point_boundary {D : Three} {c : Placement} {y : Plane}
    {f g : LinkFace} (hne : f ≠ g)
    (hf : y ∈ linkFaceRegion D c f) (hg : y ∈ linkFaceRegion D c g) :
    y ∈ linkFaceBoundary D c f ∧ y ∈ linkFaceBoundary D c g := by
  have outer (i : Fin 3) (hi : y ∈ D.placed c i)
      (ho : y ∉ interior (outerRegion c)) :
      y ∈ frontier (outerRegion c) ∧ y ∈ frontier (D.placed c i) := by
    rw [(outerClosed D c).frontier_eq,(placedClosed D c i).frontier_eq]
    exact ⟨⟨placedSubset D c i hi,ho⟩,⟨hi,fun h => ho (interior_mono (placedSubset D c i) h)⟩⟩
  cases f with
  | none =>
    cases g with
    | none => exact (hne rfl).elim
    | some i => exact outer i hg hf
  | some i =>
    cases g with
    | none =>
      have h := outer i hf hg
      exact ⟨h.2,h.1⟩
    | some j =>
      have hij : i ≠ j := fun h => hne (congrArg some h)
      exact ⟨common_point_frontier hij hf hg,common_point_frontier hij.symm hg hf⟩

/-- Every punctured contact edge, including one incident to the
exterior, comes from a pair of actual flags. -/
theorem actual_link_contact_flags {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c))
    (G : FaceGerms D c x) {f g : IncidentFace D c x} (hne : f ≠ g)
    (h : LocalContactAt x (linkFaceRegion D c f.val) (linkFaceRegion D c g.val)) :
    ∃ u v : Bool, SameGermAt x (flagArc G (f,u)) (flagArc G (g,v)) := by
  let A := G f
  let B := G g
  obtain ⟨ρ,hρ,hA⟩ := A.exhausts
  obtain ⟨tau,htau,hB⟩ := B.exhausts
  have h' : LocalContactAt x (A.incoming.carrier ∪ A.outgoing.carrier)
      (B.incoming.carrier ∪ B.outgoing.carrier) := by
    unfold LocalContactAt
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y,hy,hyD⟩ := Metric.mem_closure_iff.mp h
      (min ε (min ρ tau)) (lt_min hε (lt_min hρ htau))
    have hyb : y ∈ Metric.ball x (min ε (min ρ tau)) :=
      Metric.mem_ball.mpr (by rwa [dist_comm])
    have hym := Metric.ball_subset_ball (min_le_right ε (min ρ tau)) hyb
    obtain ⟨hf,hg⟩ := common_face_point_boundary (fun he => hne (Subtype.ext he)) hy.1.1 hy.1.2
    exact ⟨y,⟨⟨(hA.le ⟨hf,Metric.ball_subset_ball (min_le_left _ _) hym⟩).1,
      (hB.le ⟨hg,Metric.ball_subset_ball (min_le_right _ _) hym⟩).1⟩,hy.2⟩,
      hyD.trans_le (min_le_left _ _)⟩
  have heq : ((A.incoming.carrier ∪ A.outgoing.carrier) ∩
        (B.incoming.carrier ∪ B.outgoing.carrier)) \ {x} =
      (((A.incoming.carrier ∩ B.incoming.carrier) \ {x}) ∪
        ((A.incoming.carrier ∩ B.outgoing.carrier) \ {x})) ∪
      (((A.outgoing.carrier ∩ B.incoming.carrier) \ {x}) ∪
        ((A.outgoing.carrier ∩ B.outgoing.carrier) \ {x})) := by
    ext y
    simp only [mem_sdiff,mem_inter_iff,mem_union]
    tauto
  unfold LocalContactAt at h'
  rw [heq,closure_union,closure_union,closure_union] at h'
  rcases h' with (h' | h') | (h' | h')
  · exact ⟨false,false,face_arc_contact_sameGerm T A.incomingStart B.incomingStart
      A.incomingBoundary B.incomingBoundary h'⟩
  · exact ⟨false,true,face_arc_contact_sameGerm T A.incomingStart B.outgoingStart
      A.incomingBoundary B.outgoingBoundary h'⟩
  · exact ⟨true,false,face_arc_contact_sameGerm T A.outgoingStart B.incomingStart
      A.outgoingBoundary B.incomingBoundary h'⟩
  · exact ⟨true,true,face_arc_contact_sameGerm T A.outgoingStart B.outgoingStart
      A.outgoingBoundary B.outgoingBoundary h'⟩

/-- The two flags of the same face are consecutive across that face. -/
def faceFlip {D : Three} {c : Placement} {x : Plane} (a : FaceFlag D c x) :
    FaceFlag D c x := (a.1,!a.2)

def ActualFlagLink.step {D : Three} {c : Placement} {x : Plane}
    (L : ActualFlagLink D c x) (a b : FaceFlag D c x) : Prop :=
  b = faceFlip a ∨ b = L.partner a

theorem flag_same_face_reachable {D : Three} {c : Placement} {x : Plane}
    (L : ActualFlagLink D c x) {a b : FaceFlag D c x} (h : a.1 = b.1) :
    Relation.ReflTransGen L.step a b := by
  rcases a with ⟨f,u⟩
  rcases b with ⟨g,v⟩
  change f = g at h
  subst g
  cases u <;> cases v
  · exact .refl
  · exact .tail .refl (Or.inl rfl)
  · exact .tail .refl (Or.inl rfl)
  · exact .refl

/-- The finite two-flag multigraph is connected by actual seam and
face steps. In particular the local link is one connected degree-two
cycle, allowing two parallel edges between the same faces. This is
the unoriented combinatorial statement; the geometric CCW order
of the circle exits is a separate theorem. -/
theorem actualFlagLink_connected {D : Three} {c : Placement} {x : Plane}
    (T : TwoCuts (outerRegion c) (D.placed c))
    (h : (actualOwners D c x).Nonempty) (L : ActualFlagLink D c x)
    (a b : FaceFlag D c x) :
    Relation.ReflTransGen L.step a b := by
  classical
  by_contra hn
  let S : Set LinkFace := {f | ∃ v : FaceFlag D c x, v.1.val = f ∧
    Relation.ReflTransGen L.step a v}
  have ha : a.1.val ∈ S := ⟨a,rfl,.refl⟩
  have hb : b.1.val ∉ S := by
    rintro ⟨v,hv,hr⟩
    exact hn (hr.trans (flag_same_face_reachable L (Subtype.ext hv)))
  obtain ⟨k,hk,l,hl,hki,hli,hcontact⟩ :=
    actual_face_link_connected h S a.1.property b.1.property ha hb
  let f : IncidentFace D c x := ⟨k,hki⟩
  let g : IncidentFace D c x := ⟨l,hli⟩
  have hne : g ≠ f := by
    intro he
    have heq : l = k := congrArg (fun z : IncidentFace D c x => z.val) he
    exact hl (heq.symm ▸ hk)
  obtain ⟨u,v,hm⟩ := actual_link_contact_flags T L.germs (fun he => hne he.symm) hcontact
  have hp : (g,v) = L.partner (f,u) := L.exactPartner (f,u) (g,v) hne hm
  obtain ⟨w,hw,hr⟩ := hk
  have hwf : w.1 = f := Subtype.ext hw
  have hr' : Relation.ReflTransGen L.step a (f,u) :=
    hr.trans (flag_same_face_reachable L hwf)
  exact hl ⟨(g,v),rfl,hr'.tail (Or.inr hp)⟩

end CurvedDudeney.Alpha
