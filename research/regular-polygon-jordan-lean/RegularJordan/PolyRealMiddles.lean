import RegularJordan.PolyOldDrawing

/-!
# Synchronized geometric replacement of an original matched drawing

A single polygonal arc per representative is moved into all its actual
placements. The two separation tests on every source and target are
used together. No new arc or independence-of-placement certificate is
an input. The endpoint ports, nonincident-disk restrictions and
pairwise disjoint middles are computed from actual old arcs.
-/
noncomputable section
open Set Metric Schoenflies unitInterval
namespace CurvedJ3.PolyReplace
variable {C E : Type*}

structure TrimSetup (D : OldDrawing C E) (U : E → Set Plane) where
  r : ℝ
  pos : 0<r
  u : C→ℝ
  v : C→ℝ
  trim : ∀ c, RoundTrim (D.arc c) r (u c) (v c)
  sep : ∀ c, Disjoint (closedBall (D.arc c 0) r) (closedBall (D.arc c 1) r)
  disks : ∀ e f i j, D.center e i ≠ D.center f j →
    Disjoint (closedBall (D.center e i) r) (closedBall (D.center f j) r)
  noninc : ∀ e f i, D.tag e=D.tag f → (∀ j, D.center e i ≠ D.center f j) →
    Disjoint (closedBall (D.center e i) r) (D.old f)
  allowed : ∀ e i, closedBall (D.center e i) r ⊆ U e

theorem exists_trim_setup [Finite C] [Finite E] (D : OldDrawing C E) (U : E → Set Plane)
    (ho : ∀ e, IsOpen (U e)) (hfit : ∀ e, D.old e ⊆ U e) :
    Nonempty (TrimSetup D U) := by
  obtain ⟨r,hr,u,v,h,hd,hn,ha⟩ := D.physical_trims U ho hfit
  exact ⟨⟨r,hr,u,v,fun c => (h c).1,fun c => (h c).2,hd,hn,ha⟩⟩

namespace TrimSetup
variable {D : OldDrawing C E} {U : E → Set Plane}

def M (S : TrimSetup D U) (c : C) : RoundMiddle :=
  (S.trim c).toMiddle (D.continuous c) S.pos (S.sep c)

def port (S : TrimSetup D U) (e : E) (b : Bool) : Plane :=
  D.place e (if b then (S.M (D.cls e)).q else (S.M (D.cls e)).p)

theorem trimmed_parameter {S : TrimSetup D U} {c : C} {t : ℝ}
    (ht : t ∈ Icc (S.u c) (S.v c)) : t ∈ Ioo (0:ℝ) 1 :=
  ⟨((S.trim c).left_positive S.pos).trans_le ht.1,
    ht.2.trans_lt ((S.trim c).right_lt_one S.pos)⟩

def oldMiddle (S : TrimSetup D U) (e : E) : Set Plane := D.place e '' (S.M (D.cls e)).K

theorem middle_in_open (S : TrimSetup D U) (e : E) :
    S.oldMiddle e ⊆ D.place e '' (D.arc (D.cls e) '' Ioo 0 1) := by
  rintro z ⟨_,⟨t,ht,rfl⟩,rfl⟩
  exact ⟨_,⟨t,trimmed_parameter ht,rfl⟩,rfl⟩

theorem middle_in_old (S : TrimSetup D U) (e : E) : S.oldMiddle e ⊆ D.old e :=
  (S.middle_in_open e).trans (image_mono (image_mono Ioo_subset_Icc_self))

theorem port_in_middle (S : TrimSetup D U) (e : E) (b : Bool) : S.port e b ∈ S.oldMiddle e := by
  cases b
  · exact ⟨_,(S.M _).p_mem,rfl⟩
  · exact ⟨_,(S.M _).q_mem,rfl⟩

theorem port_dist (S : TrimSetup D U) (e : E) (b : Bool) :
    dist (S.port e b) (D.center e b)=S.r := by
  cases b
  · exact (D.place e).isometry.dist_eq _ _ |>.trans (S.M _).p_sphere
  · exact (D.place e).isometry.dist_eq _ _ |>.trans (S.M _).q_sphere

theorem old_middle_disjoint (S : TrimSetup D U) {e f : E} (hne : e≠f) (htag : D.tag e=D.tag f) :
    Disjoint (S.oldMiddle e) (S.oldMiddle f) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨_,⟨s,hs,rfl⟩,rfl⟩ ⟨_,⟨t,ht,rfl⟩,h⟩
  have hs' := trimmed_parameter hs
  have ht' := trimmed_parameter ht
  have h0 := D.cross e f hne htag s ⟨hs'.1.le,hs'.2.le⟩ t ⟨ht'.1.le,ht'.2.le⟩ h.symm
  rcases h0.1 with h | h
  · exact hs'.1.ne' h
  · exact hs'.2.ne h

private def excluded (S : TrimSetup D U) (e : E) : Set Plane :=
  ⋂ k : {k : E × Bool // D.tag k.1=D.tag e ∧ ∀ j, D.center k.1 k.2 ≠ D.center e j},
     (closedBall (D.center k.val.1 k.val.2) S.r)ᶜ

private theorem excluded_open [Finite E] (S : TrimSetup D U) (e : E) : IsOpen (S.excluded e) :=
  isOpen_iInter_of_finite (fun _ => isClosed_closedBall.isOpen_compl)

private theorem old_in_excluded (S : TrimSetup D U) (e : E) : D.old e ⊆ S.excluded e := by
  intro x hx
  apply mem_iInter.mpr
  exact fun k hk => Set.disjoint_left.mp (S.noninc _ _ _ k.property.1 k.property.2) hk hx

/-- Simultaneous middle lists, now with the physical closed-ball visit
test for *every* vertex of the same drawing. Only open constraints on
the original open edge, not constraints on a guessed new path, remain. -/
theorem real_middles [Finite E] (S : TrimSetup D U)
    (W : E → Set Plane) (hW : ∀ e, IsOpen (W e))
    (hfit : ∀ e, D.place e '' (D.arc (D.cls e) '' Ioo 0 1) ⊆ W e) :
    ∃ t : C → List Plane,
      (∀ c, let m := S.M c
            let P := poly (m.p::t c)
            IsArcList (m.p::t c) ∧ lastP m.p (t c)=m.q ∧
            P ∩ closedBall m.a m.r={m.p} ∧ P ∩ closedBall m.b m.s={m.q} ∧
            (m.K=segment ℝ m.p m.q → P=m.K)) ∧
      (let N := fun e => D.place e '' poly ((S.M (D.cls e)).p::t (D.cls e))
       (∀ e, N e ⊆ W e) ∧
       (∀ e f, e≠f → D.tag e=D.tag f → Disjoint (N e) (N f)) ∧
       (∀ e i, S.port e i ∈ N e) ∧
       (∀ e f i z, D.tag e=D.tag f → z∈N f → z∈closedBall (D.center e i) S.r →
           ∃ j, D.center f j=D.center e i ∧ z=S.port f j)) := by
  let V e := W e ∩ S.excluded e
  obtain ⟨t,ht,ha,hdis⟩ := synchronous_middle_family S.M D.cls D.place V
    (fun e => (hW e).inter (S.excluded_open e))
    (fun e x hx => ⟨hfit e (S.middle_in_open e hx),S.old_in_excluded e (S.middle_in_old e hx)⟩)
    (fun e f => e≠f ∧ D.tag e=D.tag f) (fun _ _ h => S.old_middle_disjoint h.1 h.2)
  let N := fun e => D.place e '' poly ((S.M (D.cls e)).p::t (D.cls e))
  have hp (e : E) (i : Bool) : S.port e i ∈ N e := by
    cases i
    · exact ⟨_,head_mem_poly (List.cons_ne_nil _ _),rfl⟩
    · exact ⟨_,(ht (D.cls e)).2.1 ▸ lastP_mem_poly _ _,rfl⟩
  have at_own (e : E) (j : Bool) {z : Plane} (hz : z∈N e)
      (hb : z∈closedBall (D.center e j) S.r) : z=S.port e j := by
    obtain ⟨y,hy,rfl⟩ := hz
    cases j
    · have hd : dist y (S.M (D.cls e)).a ≤ S.r :=
        (D.place e).isometry.dist_eq _ _ ▸ mem_closedBall.mp hb
      have he := (ht (D.cls e)).2.2.1
      have hm : y∈poly ((S.M (D.cls e)).p::t (D.cls e)) ∩
          closedBall (S.M (D.cls e)).a (S.M (D.cls e)).r := ⟨hy,hd⟩
      rw [he] at hm
      exact congrArg (D.place e) (mem_singleton_iff.mp hm)
    · have hd : dist y (S.M (D.cls e)).b ≤ S.r :=
        (D.place e).isometry.dist_eq _ _ ▸ mem_closedBall.mp hb
      have he := (ht (D.cls e)).2.2.2.1
      have hm : y∈poly ((S.M (D.cls e)).p::t (D.cls e)) ∩
          closedBall (S.M (D.cls e)).b (S.M (D.cls e)).s := ⟨hy,hd⟩
      rw [he] at hm
      exact congrArg (D.place e) (mem_singleton_iff.mp hm)
  refine ⟨t,ht,fun e x hx => (ha e hx).1,fun e f he hf => hdis e f ⟨he,hf⟩,hp,?_⟩
  intro e f i z htag hz hball
  by_cases h : ∃ j, D.center f j=D.center e i
  · obtain ⟨j,hj⟩ := h
    exact ⟨j,hj,at_own f j hz (hj ▸ hball)⟩
  · have hn : ∀ j, D.center e i ≠ D.center f j := fun j h' => h ⟨j,h'.symm⟩
    exact ((mem_iInter.mp (ha f hz).2 ⟨(e,i),htag,hn⟩) hball).elim

end TrimSetup
end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.TrimSetup.real_middles
