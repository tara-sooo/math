import RegularJordan.ActualCapVertices

/-! # Actual successors, previous wings and the refined-vertex bijection

The refined exterior vertices are spatial points. Each one belongs to
exactly one residual complementary arc, and the two sides of a physical
cap record lead to the two different gaps of its two untrimmed vertices.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function MiddleSlots
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

theorem refined_remaining {x : Plane} (h : x ∈ refined d b) : x ∈ residual d b := by
  refine ⟨h.1,?_⟩
  intro he
  obtain ⟨z,hz⟩ := mem_iUnion.mp he
  obtain ⟨t,ht,et⟩ := (open_mid (z := z)).ge hz
  exact h.2 (mem_iUnion.mpr ⟨z,t,z.1.1.trim.2 ⟨ht.1.le,ht.2.le⟩,et⟩)

abbrev Vertices (p : Pieces d) (b : Bool) := {x : Plane // x∈refined d b ∧ contains p (b,x)}

theorem covered_has_ports (full : (⋃ z : Port d b, fullClosed z)=rim d b) : Nonempty (Port d b) := by
  obtain ⟨x,hx⟩ := (Alpha.jordanCurve_iff_upstream.mp (rim_jordan d b)).isConnected.nonempty
  obtain ⟨z,_⟩ := mem_iUnion.mp (full.ge hx)
  exact ⟨z⟩

def vertexOf (full : (⋃ z : Port d b, fullClosed z)=rim d b) (g : Gap0 d b) :=
  (unique_refined full g).choose
theorem vertex_spec (full : (⋃ z : Port d b, fullClosed z)=rim d b) (g : Gap0 d b) :
    vertexOf full g ∈ (arc g).carrier ∧ vertexOf full g ∈ refined d b :=
  (unique_refined full g).choose_spec.1

def readVertex (p : Pieces d) (full : (⋃ z : Port d b, fullClosed z)=rim d b) (g : Gaps p b) :
    Vertices p b :=
  ⟨vertexOf full g.1,(vertex_spec full g.1).2,gap_contains p g (vertex_spec full g.1).1⟩

theorem readVertex_bijective (p : Pieces d) (full : (⋃ z : Port d b, fullClosed z)=rim d b) :
    Bijective (readVertex p full) := by
  constructor
  · intro g h he
    apply Subtype.ext
    have same : vertexOf full g.1=vertexOf full h.1 := congrArg Subtype.val he
    by_contra hn
    exact disjoint_left.mp (gap0_apart g.1 h.1 hn) (vertex_spec full g.1).1
      (same ▸ (vertex_spec full h.1).1)
  · intro x
    obtain ⟨g,hg⟩ := mem_iUnion.mp ((all_gaps (covered_has_ports full)).ge (refined_remaining x.2.1))
    let a : Gaps p b := ⟨g,x.1,hg,x.2.2⟩
    have eq := (unique_refined full g).unique (vertex_spec full g) ⟨hg,x.2.1⟩
    exact ⟨a,Subtype.ext eq⟩

def gapVertices (p : Pieces d) (full : (⋃ z : Port d b, fullClosed z)=rim d b) :
    Gaps p b ≃ Vertices p b := Equiv.ofBijective _ (readVertex_bijective p full)

/-- The original-coordinate form of the exterior bijection in EULER. -/
def actualVertexEnds (p : Pieces d) (full : (⋃ z : Port d b, fullClosed z)=rim d b) :
    Rect.Rim p b ≃ Vertices p b × Bool :=
  (gapEnds p b).trans ((gapVertices p full).prodCongr (Equiv.refl Bool))

def trimTip (a : WingIndex d b) := CapPort.point a.1.1 (Flags.time a.1.1.1 a.2)
theorem trimTip_marked (a : WingIndex d b) : trimTip a ∈ marked d b := by
  obtain ⟨z,e⟩ := a
  cases e
  · exact marks_spec.mpr ⟨z,Or.inl rfl⟩
  · exact marks_spec.mpr ⟨z,Or.inr rfl⟩

def adjacent (a : WingIndex d b) : Gap0 d b := (at_mark (trimTip_marked a)).choose
theorem trimTip_adjacent (a : WingIndex d b) : trimTip a ∈ (arc (adjacent a)).carrier :=
  (at_mark (trimTip_marked a)).choose_spec.1

theorem trimTip_wing (a : WingIndex d b) : trimTip a ∈ wing a := by
  obtain ⟨z,e⟩ := a
  obtain ⟨hl,_,hr⟩ := strict_trim z.1.1
  cases e
  · exact ⟨_,right_mem_Icc.mpr hl.le,rfl⟩
  · exact ⟨_,left_mem_Icc.mpr hr.le,rfl⟩

theorem adjacent_ends (full : (⋃ z : Port d b, fullClosed z)=rim d b) (a : WingIndex d b) :
    (trimTip a=(arc (adjacent a)).start ∨ trimTip a=(arc (adjacent a)).finish) ∧
      wing a ⊆ (arc (adjacent a)).carrier ∧ vertexOf full (adjacent a)=center a := by
  have w := wing_in_gap (trimTip_wing a) (trimTip_adjacent a)
  exact ⟨(exact_arc_end _ (trimTip_adjacent a)).mp (trimTip_marked a),w,
    (unique_refined full _).unique (vertex_spec full _) ⟨w (center_mem a),center_refined a⟩⟩

theorem distinct_adjacent (full : (⋃ z : Port d b, fullClosed z)=rim d b) (z : Port d b) :
    adjacent (z,false) ≠ adjacent (z,true) := by
  intro same
  exact proper z (((adjacent_ends full (z,false)).2.2.symm.trans
    ((congrArg (vertexOf full) same).trans (adjacent_ends full (z,true)).2.2)))

/-- Every refined exterior vertex has precisely two distinct incident full
return arcs. The true arc data give this, not a prescribed valence. -/
theorem true_degree_two (full : (⋃ z : Port d b, fullClosed z)=rim d b) {x : Plane}
    (hx : x ∈ refined d b) :
    ∃ z w : Port d b, z≠w ∧ ∀ u : Port d b, x ∈ fullClosed u ↔ u=z ∨ u=w := by
  choose A hA hL hR using fun z : Port d b => Delta.arc_from_upstream (full_arc z)
  have ho (z : Port d b) : Beta.arcOpen (A z)=fullOpen z := by
    rw [Beta.arcOpen,hA,hL,hR,full_trim]
  have cover (y : Plane) (hy : y∈rim d b) : ∃ i, y∈(A i).carrier := by
    obtain ⟨v,hv⟩ := mem_iUnion.mp (full.ge hy)
    exact ⟨v,(hA v).ge hv⟩
  obtain ⟨v,hv⟩ := mem_iUnion.mp (full.ge hx.1)
  have hvv : x=head v ∨ x=foot v := by
    by_contra hn
    exact hx.2 (mem_iUnion.mpr ⟨v,(full_trim v).ge ⟨hv,hn⟩⟩)
  have eh : head v∈refined d b := center_refined (v,false)
  have ef : foot v∈refined d b := center_refined (v,true)
  have get {y : Plane} (yh:y ∈ refined d b) (ne:x≠y) :
      ∃ i j : Port d b, i ≠ j ∧ ∀ c, x∈(A c).carrier ↔ c=i ∨ c=j := by
    apply CurvedJ3.RealStar.two_at_jordan (M := refined d b) (q := y) (rim_jordan d b) A (fun i => (hA i).le.trans (full_rim i)) cover
    · intro i j neq; rw [ho,hA]; exact full_sep i j neq
    · intro i; rw [ho]; exact disjoint_left.mpr fun _ h₁ h₂ => h₂.2 (mem_iUnion.mpr ⟨i,h₁⟩)
    · exact hx.1
    · exact yh.1
    · exact ne
    · exact hx
    · exact yh
  have both : ∃ i j : Port d b, i ≠ j ∧ ∀ c, x∈(A c).carrier ↔ c=i ∨ c=j :=
    hvv.elim (fun e => get ef (fun eq => proper v (e.symm.trans eq)))
      (fun e => get eh (fun eq => proper v (eq.symm.trans e)))
  obtain ⟨i,j,hn,h⟩ := both
  exact ⟨i,j,hn,fun u => by rw [← hA]; exact h u⟩

#print axioms actualVertexEnds
#print axioms adjacent_ends
#print axioms true_degree_two
end RegularJordan.ActualSlots.Cap
