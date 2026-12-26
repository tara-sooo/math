import RegularJordan.ActualCapGaps

/-! A component with a numbered rectangle necessarily has a real cap gap.
Follow a genuine trim flag along its original finite band to a cap. The
argument uses actual residual states and does not insert an abstract
boundary circuit or a chosen cap label. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function Relation MiddleSlots
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

theorem flags_survive (u : Dynamics.State d) {z : Visit d × Bool} (he : intrinsic d u = Flags.key z) :
    survives u := by
  unfold survives
  rw [he]
  apply Rect.marked_remains
  obtain ⟨v,e⟩ := z
  let j : Index d v.owner := ⟨v,rfl⟩
  cases e
  · exact marks_spec.mpr ⟨j,Or.inl rfl⟩
  · exact marks_spec.mpr ⟨j,Or.inr rfl⟩

theorem iterate_survives (u : Dynamics.State d) (k : ℕ) : survives ((F d)^[k] u) ↔ survives u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    exact (survives_seam _).trans ((survives_motion _).trans ih)

theorem follow_survivor (u : Dynamics.State d) (hu : survives u) (k : ℕ) :
    ∃ a c : ActualSlots.State d, realizes a u ∧ realizes c ((F d)^[k] u) ∧ ReflTransGen (Move d) a c := by
  obtain ⟨a,ha⟩ := realize hu
  have go (n : ℕ) : ∃ c : ActualSlots.State d, realizes c ((F d)^[n] u) ∧ ReflTransGen (Move d) a c := by
    induction n with
    | zero => exact ⟨a,ha,.refl⟩
    | succ n ih =>
      obtain ⟨c,hc,path⟩ := ih
      obtain ⟨v,hv⟩ := realize ((iterate_survives u (n+1)).mpr hu)
      refine ⟨v,hv,.tail (.tail path (flip_move c)) (advance hc ?_)⟩
      rwa [iterate_succ_apply'] at hv
  obtain ⟨c,hc,path⟩ := go k
  exact ⟨a,c,ha,hc,path⟩

theorem linked_symm {p q : Pieces d} (h : linked p q) : linked q p := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨x,hp,hq⟩ := h
    exact (ReflTransGen.single ⟨x,hq,hp⟩).trans ih

theorem rectangle_reaches_gap (p : Pieces d) (a : Rect.Selected p) :
    ∃ b : Bool, Nonempty (Gaps p b) := by
  let A : Rect.R d × Bool := (a.val,false)
  let z := Rect.matching d A
  let B := z.1.1
  let t := Flags.time B z.2
  have ht : t∈B.1.1 := Flags.inside B z.2
  obtain ⟨x,y,hx,ex,_,hvisit⟩ := z.1.actual ht
  let j := z.1.2.val
  let u := (F d)^[j] x
  have hkey : intrinsic d u = Flags.key z := hvisit
  obtain ⟨start,seen,hs,he,path⟩ := follow_survivor x ((iterate_survives x j).mp (flags_survive u hkey)) j
  let b := u.1.1
  have eu : (Rect.occurrences d b A).val = u := by
    apply intrinsic_same_tag d _ _ (Rect.occurrences d b A).2.1
    exact (Rect.exact_key b A).trans ((Rect.actual A).choose_spec.symm.trans hkey.symm)
  have tagpos : site (Rect.point b A) = site seen := by
    apply Prod.ext
    · exact he.1.symm
    · change position d (Rect.point b A) = position d seen
      rw [← Rect.exact_pos,he.2.2]
      exact congrArg (fun v : Dynamics.State d => v.1.2.2) eu
  have lk : linked p seen.slot := extend (a := Rect.point b A) (c := seen) a.2 tagpos
  have ls : linked p start.slot := lk.trans (linked_symm (walk_stays (p := start.slot) .refl path))
  have portSeen := B.at_step ht ex (i := 0) B.route.positive
  obtain ⟨f,hf,hp⟩ := CapPort.only_ends B ht hx.1 portSeen
  let v : Port d x.1.1 := ⟨(B,f),hf⟩
  have hm : x.1.2.2 ∈ marked d x.1.1 := by
    refine marks_spec.mpr ⟨v,?_⟩
    cases e : z.2
    · left
      have e' : t=B.lo := by simp [t,Flags.time,e]
      exact (e' ▸ hp).symm
    · right
      have e' : t=B.hi := by simp [t,Flags.time,e]
      exact (e' ▸ hp).symm
  obtain ⟨g,hg,_⟩ := at_mark hm
  exact ⟨x.1.1,⟨⟨g,x.1.2.2,hg,start,ls,Prod.ext hs.1 hs.2.2⟩⟩⟩

#print axioms follow_survivor
#print axioms rectangle_reaches_gap
end RegularJordan.ActualSlots.Cap
