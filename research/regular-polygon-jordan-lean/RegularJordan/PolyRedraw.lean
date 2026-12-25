import RegularJordan.PolyRealMiddles

/-!
# Simultaneously redraw a finite original matched straight-and-curved graph

Starting from the original arcs, their congruence placements and the
usual same-tag embedding test, construct one actual finite vertex list
per representative. Its moved copies are simultaneously embedded in both
drawings, agree with every frozen straight edge, and satisfy all chosen
full-edge and middle-edge constraints. Convex constraints contain the
radials without any differentiability or incident tangents.
-/
noncomputable section
open Set Metric Schoenflies unitInterval
namespace CurvedJ3.PolyReplace
variable {C E : Type*}

/-- The family conclusion, deliberately retaining the actual moved
sources of each edge and the individual endpoint labels. -/
theorem OldDrawing.redraw [Finite C] [Finite E] (D : OldDrawing C E)
    (U W : E → Set Plane) (hU : ∀ e, IsOpen (U e)) (hW : ∀ e, IsOpen (W e))
    (hUfit : ∀ e, D.old e ⊆ U e)
    (hWfit : ∀ e, D.place e '' (D.arc (D.cls e) '' Ioo 0 1) ⊆ W e) :
    ∃ l : C → List Plane,
      (∀ c, IsArcList (l c) ∧ IsArcBetween (poly (l c)) (D.arc c 0) (D.arc c 1) ∧
        (D.arc c '' I=segment ℝ (D.arc c 0) (D.arc c 1) → poly (l c)=D.arc c '' I)) ∧
      (let B := fun e => D.place e '' poly (l (D.cls e))
       (∀ e, B e ⊆ U e) ∧
       (∀ e f, e≠f → D.tag e=D.tag f → ∀ z, z∈B e → z∈B f →
         ∃ i j, z=D.center e i ∧ z=D.center f j) ∧
       (∀ e (H : Set Plane), Convex ℝ H → D.old e ⊆ H →
         (D.arc (D.cls e) '' I=segment ℝ (D.arc (D.cls e) 0) (D.arc (D.cls e) 1) ∨ W e ⊆ H) →
         B e ⊆ H)) := by
  obtain ⟨S⟩ := exists_trim_setup D U hU hUfit
  have hOpenOld (e : E) : D.place e '' (D.arc (D.cls e) '' Ioo 0 1) ⊆ D.old e :=
    image_mono (image_mono Ioo_subset_Icc_self)
  obtain ⟨t,ht,hmid⟩ := S.real_middles (fun e => U e ∩ W e) (fun e => (hU e).inter (hW e))
    (fun e x hx => ⟨hUfit e (hOpenOld e hx),hWfit e hx⟩)
  let l c := (S.M c).a :: (S.M c).p :: (t c ++ [(S.M c).b])
  let N e := D.place e '' poly ((S.M (D.cls e)).p :: t (D.cls e))
  let B e := D.place e '' poly (l (D.cls e))
  have glue (c : C) := (S.M c).glue_radials (t c) (ht c).1 (ht c).2.1
    (ht c).2.2.1 (ht c).2.2.2.1
  have frozen (c : C) (h : D.arc c '' I=segment ℝ (D.arc c 0) (D.arc c 1)) :
      poly (l c)=D.arc c '' I := by
    have ol : IsArcBetween (D.arc c '' I) (D.arc c 0) (D.arc c 1) :=
      ⟨D.arc c,D.continuous c,D.injective c,rfl,rfl,rfl⟩
    have hK := (S.trim c).straight_middle (D.continuous c) (D.injective c) h
    have hm := (ht c).2.2.2.2 hK
    have ha : (S.M c).a ∈ D.arc c '' I := ⟨0,zero_mem_I,rfl⟩
    have hb : (S.M c).b ∈ D.arc c '' I := ⟨1,one_mem_I,rfl⟩
    have hp : (S.M c).p ∈ D.arc c '' I := ⟨_,(S.trim c).left_mem,rfl⟩
    have hq : (S.M c).q ∈ D.arc c '' I := ⟨_,(S.trim c).right_mem,rfl⟩
    have hcv : Convex ℝ (D.arc c '' I) := by rw [h]; apply convex_segment
    refine (glue c).2.1.eq_of_subset_arc ol ol ?_ Subset.rfl
    rw [(glue c).2.2,hm]
    apply union_subset (hcv.segment_subset ha hp)
    apply union_subset _ (hcv.segment_subset hq hb)
    exact image_mono fun s hs => ⟨(S.trim c).left_mem.1.trans hs.1,hs.2.trans (S.trim c).right_mem.2⟩
  have image_seg (e : E) (x y : Plane) :
      D.place e '' segment ℝ x y=segment ℝ (D.place e x) (D.place e y) :=
    image_segment ℝ (D.place e).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap x y
  have whole (e : E) : B e=N e ∪ ⋃ i, segment ℝ (D.center e i) (S.port e i) := by
    change D.place e '' poly (l (D.cls e))=_
    rw [show poly (l (D.cls e))=_ from (glue (D.cls e)).2.2,image_union,image_union,image_seg,image_seg]
    change segment ℝ (D.center e false) (S.port e false) ∪
      (N e ∪ segment ℝ (S.port e true) (D.center e true))=_
    rw [segment_symm ℝ (S.port e true) (D.center e true)]
    ext x
    constructor
    · rintro (h | h | h)
      · exact Or.inr (mem_iUnion.mpr ⟨false,h⟩)
      · exact Or.inl h
      · exact Or.inr (mem_iUnion.mpr ⟨true,h⟩)
    · rintro (h|h)
      · exact Or.inr (Or.inl h)
      · obtain ⟨b,hb⟩ := mem_iUnion.mp h
        cases b
        · exact Or.inl hb
        · exact Or.inr (Or.inr hb)
  refine ⟨l,fun c => ⟨(glue c).1,(glue c).2.1,frozen c⟩,?_,?_,?_⟩
  · intro e
    change B e ⊆ U e
    rw [whole]
    apply union_subset (fun x hx => (hmid.1 e hx).1)
    exact iUnion_subset fun i => (round_segment_subset S.pos.le (S.port_dist e i).le).trans (S.allowed e i)
  · intro e f he htag z hz hz'
    apply assembled_edges_meet_only_at_vertices (fun e f => e≠f ∧ D.tag e=D.tag f)
      D.center S.port N S.pos hmid.2.2.1 S.port_dist
      (fun e f h => hmid.2.1 e f h.1 h.2) (fun e f _ i j => S.disks e f i j)
      (fun e f h => ⟨fun i z hz hd => hmid.2.2.2 e f i z h.2 hz hd,
        fun j z hz hd => hmid.2.2.2 f e j z h.2.symm hz hd⟩) e f ⟨he,htag⟩ z
    · exact whole e ▸ hz
    · exact whole f ▸ hz'
  · intro e H hconv hold hsf
    change B e ⊆ H
    rcases hsf with hs|hw
    · change D.place e '' poly (l (D.cls e)) ⊆ H
      rw [frozen _ hs]; exact hold
    · rw [whole]
      apply union_subset (fun x hx => hw ((hmid.1 e hx).2))
      exact iUnion_subset fun i => hconv.segment_subset (hold (D.center_mem e i))
        (hold (S.middle_in_old e (S.port_in_middle e i)))

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.OldDrawing.redraw
