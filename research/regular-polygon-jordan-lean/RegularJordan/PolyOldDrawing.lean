import RegularJordan.PolyAssembly
import Schoenflies.Subarc
import Schoenflies.MatchedArc

/-!
# Trimming a finite actual matched drawing, in its two physical placements

The input specifies only the original continuous injective parameter
arcs, actual representative motions, and the old embedding test for
distinct physical edges on the same tag. Vertices are the old endpoint
coordinates, not abstract points to be separated by fiat.
-/
noncomputable section
open Set Metric Schoenflies unitInterval
namespace CurvedJ3.PolyReplace

/-- Take one radius working for all actual vertices and all the closed
obstacles they actually avoid. This includes fixed compact escape
guards, entire nonincident old edges, and complements of allowed tubes. -/
theorem uniform_vertex_clearance {V K : Type*} [Finite V] [Finite K]
    (c : V → Plane) (A : K → Set Plane) (hA : ∀ k, IsClosed (A k)) :
    ∃ ε > 0, ∀ r, 0 < r → r ≤ ε →
      (∀ i j, c i ≠ c j → Disjoint (closedBall (c i) r) (closedBall (c j) r)) ∧
      (∀ i k, c i ∉ A k → Disjoint (closedBall (c i) r) (A k)) := by
  let P (z : V × (V ⊕ K)) (s : ℝ) : Prop := match z.2 with
    | .inl j => c z.1 ≠ c j → Disjoint (closedBall (c z.1) s) (closedBall (c j) s)
    | .inr k => c z.1 ∉ A k → Disjoint (closedBall (c z.1) s) (A k)
  have down (z : V × (V ⊕ K)) {r s : ℝ} (hrs : r ≤ s) (h : P z s) : P z r := by
    obtain ⟨i,j|k⟩ := z
    · exact fun hn => (h hn).mono (closedBall_subset_closedBall hrs) (closedBall_subset_closedBall hrs)
    · exact fun hn => (h hn).mono_left (closedBall_subset_closedBall hrs)
  have ex (z : V × (V ⊕ K)) : ∃ r>0, P z r := by
    obtain ⟨i,j|k⟩ := z
    · by_cases h : c i=c j
      · exact ⟨1,zero_lt_one,fun hn => (hn h).elim⟩
      · have hd := dist_pos.mpr h
        exact ⟨dist (c i) (c j)/3,by linarith,fun _ => closedBall_disjoint_closedBall (by linarith)⟩
    · by_cases h : c i ∈ A k
      · exact ⟨1,zero_lt_one,fun hn => (hn h).elim⟩
      · obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (hA k).isOpen_compl (c i) h
        refine ⟨r/2,by linarith,fun _ => Set.disjoint_left.mpr ?_⟩
        exact fun x hx => hb (closedBall_subset_ball (by linarith : r/2<r) hx)
  obtain ⟨ε,hε,hall⟩ := exists_pos_forall_of_finite
    (finite_univ : (univ : Set (V × (V ⊕ K))).Finite)
    (P:=P) (fun z _ _ _ hrs h => down z hrs h) (fun z _ => ex z)
  exact ⟨ε,hε,fun _ _ hrs => ⟨fun i j => down (i,Sum.inl j) hrs (hall (i,Sum.inl j) (mem_univ _)),
    fun i k => down (i,Sum.inr k) hrs (hall (i,Sum.inr k) (mem_univ _))⟩⟩

structure OldDrawing (C E : Type*) where
  arc : C → ℝ → Plane
  continuous : ∀ c, ContinuousOn (arc c) I
  injective : ∀ c, InjOn (arc c) I
  cls : E → C
  place : E → Plane ≃ᵢ Plane
  tag : E → Bool
  cross : ∀ e f, e ≠ f → tag e=tag f → ∀ s∈I, ∀ t∈I,
    place e (arc (cls e) s)=place f (arc (cls f) t) →
      (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)

def endpoint : Bool → ℝ | false => 0 | true => 1

theorem endpoint_in_I (b : Bool) : endpoint b ∈ I := by cases b <;> simp [endpoint]

def OldDrawing.old {C E : Type*} (D : OldDrawing C E) (e : E) : Set Plane :=
  D.place e '' (D.arc (D.cls e) '' I)

def OldDrawing.center {C E : Type*} (D : OldDrawing C E) (e : E) (b : Bool) : Plane :=
  D.place e (D.arc (D.cls e) (endpoint b))

theorem OldDrawing.center_mem {C E : Type*} (D : OldDrawing C E) (e : E) (b : Bool) :
    D.center e b ∈ D.old e := ⟨_,⟨_,endpoint_in_I b,rfl⟩,rfl⟩

theorem OldDrawing.compact_old {C E : Type*} (D : OldDrawing C E) (e : E) :
    IsCompact (D.old e) :=
  (isCompact_Icc.image_of_continuousOn (D.continuous (D.cls e))).image (D.place e).continuous

theorem OldDrawing.other_misses_center {C E : Type*} (D : OldDrawing C E)
    {e f : E} (ht : D.tag e=D.tag f) (i : Bool) (hne : ∀ j, D.center e i≠D.center f j) :
    D.center e i ∉ D.old f := by
  rintro ⟨_,⟨t,ht',rfl⟩,h⟩
  have hef : e≠f := by rintro rfl; exact hne i rfl
  have hs := (D.cross e f hef ht (endpoint i) (endpoint_in_I i) t ht' h.symm).2
  rcases hs with rfl|rfl
  · exact hne false h.symm
  · exact hne true h.symm

theorem RoundTrim.left_positive {f : ℝ→Plane} {r u v : ℝ} (h : RoundTrim f r u v) (hr : 0<r) :
    0<u := lt_of_le_of_ne h.left_mem.1 (by
      rintro rfl; exact hr.ne (by simpa only [dist_self] using h.left_dist))
theorem RoundTrim.right_lt_one {f : ℝ→Plane} {r u v : ℝ} (h : RoundTrim f r u v) (hr : 0<r) :
    v<1 := lt_of_le_of_ne h.right_mem.2 (by
      rintro rfl; exact hr.ne (by simpa only [dist_self] using h.right_dist))

/-- Every ordered trim middle of a straight original arc is the
literal segment between its two ports. Uses uniqueness of a subarc
inside a Jordan arc rather than assuming monotonicity of arclength. -/
theorem RoundTrim.straight_middle {f : ℝ → Plane} {r u v : ℝ}
    (t : RoundTrim f r u v) (hc : ContinuousOn f I) (hi : InjOn f I)
    (hf : f '' I=segment ℝ (f 0) (f 1)) :
    f '' Icc u v=segment ℝ (f u) (f v) := by
  have hneq : f u ≠ f v := fun he => t.ordered.ne (hi t.left_mem t.right_mem he)
  have ho : IsArcBetween (f '' I) (f 0) (f 1) := ⟨f,hc,hi,rfl,rfl,rfl⟩
  have hM : IsArcBetween (f '' Icc u v) (f u) (f v) := by
    simpa only [uIcc_of_le t.ordered.le] using
      isArcBetween_subarc_of_injOn_I hc hi t.left_mem t.right_mem t.ordered.ne
  have hQ := isArcBetween_segment hneq
  have hm : f '' Icc u v ⊆ f '' I := image_mono fun s hs =>
    ⟨t.left_mem.1.trans hs.1,hs.2.trans t.right_mem.2⟩
  have hp : f u ∈ f '' I := ⟨_,t.left_mem,rfl⟩
  have hq : f v ∈ f '' I := ⟨_,t.right_mem,rfl⟩
  have hs : segment ℝ (f u) (f v) ⊆ f '' I := by
    rw [hf] at hp hq ⊢; exact (convex_segment (f 0) (f 1)).segment_subset hp hq
  exact hM.eq_of_subset_arc hQ ho hm hs

/-- Select the radius and the symmetric trims for the **whole** real
drawing at once. Every nonincident old edge avoids the entire vertex
disk and each vertex disk is inside its own prescribed open constraint.
No gap parameter, positive angular separation or distance certificate
is included in the input old drawing. -/
theorem OldDrawing.physical_trims {C E : Type*} [Finite C] [Finite E] (D : OldDrawing C E)
    (U : E → Set Plane) (ho : ∀ e, IsOpen (U e)) (hfit : ∀ e, D.old e ⊆ U e) :
    ∃ r > 0, ∃ u v : C → ℝ,
      (∀ c, RoundTrim (D.arc c) r (u c) (v c) ∧
        Disjoint (closedBall (D.arc c 0) r) (closedBall (D.arc c 1) r)) ∧
      (∀ e f i j, D.center e i ≠ D.center f j →
        Disjoint (closedBall (D.center e i) r) (closedBall (D.center f j) r)) ∧
      (∀ e f i, D.tag e=D.tag f → (∀ j, D.center e i ≠ D.center f j) →
        Disjoint (closedBall (D.center e i) r) (D.old f)) ∧
      (∀ e i, closedBall (D.center e i) r ⊆ U e) := by
  let A : E ⊕ E → Set Plane := Sum.elim D.old (fun e => (U e)ᶜ)
  have hc : ∀ j, IsClosed (A j) := by
    rintro (e|e); exact (D.compact_old e).isClosed; exact (ho e).isClosed_compl
  obtain ⟨a,ha,ha'⟩ := uniform_vertex_clearance (fun z : E × Bool => D.center z.1 z.2) A hc
  obtain ⟨b,hb,hb'⟩ := common_round_radius D.arc D.continuous D.injective
    (show (0:ℝ)<1/3 by norm_num) (show (2:ℝ)/3<1 by norm_num)
  let r := min a b
  have hr : 0<r := lt_min ha hb
  have hin := ha' r hr (min_le_left _ _)
  have hsep := hb' r hr (min_le_right _ _)
  have ex (c : C) := exists_round_trim (D.continuous c) hr (hsep c).1
    (show (1:ℝ)/3≤2/3 by norm_num) (hsep c).2.1 (hsep c).2.2
  choose u v hUV using ex
  refine ⟨r,hr,u,v,fun c => ⟨(hUV c).1,(hsep c).1⟩,?_,?_,?_⟩
  · exact fun e f i j => hin.1 (e,i) (f,j)
  · exact fun e f i ht hn => hin.2 (e,i) (.inl f) (D.other_misses_center ht i hn)
  · intro e i x hx
    have hnot : D.center e i ∉ A (.inr e) := fun h => h (hfit e (D.center_mem e i))
    by_contra h
    exact Set.disjoint_left.mp (hin.2 (e,i) (.inr e) hnot) hx h

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.OldDrawing.physical_trims
#print axioms CurvedJ3.PolyReplace.RoundTrim.straight_middle
