-- MODIFIED source layout / imports for Lean 4.32.2 by the RegularJordan port.
-- Based on Kaito Ariga, kanicoro0/regular-polygon-dissection, 757b4a18eea87584707afe09edc34cd3d36325cd.
-- Apache-2.0. See the vendor license and attribution.
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Data.ZMod.Units
import PortedPolygonal.Chunk000
import PortedPolygonal.Chunk001
import PortedPolygonal.Chunk005
import PortedPolygonal.Chunk006
import PortedPolygonal.Chunk007

section
-- Source: PolygonDissection/Research/EndpointGeometry/BoundaryMarks.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.EndpointGeometry.Germs
-- import hoisted: import PolygonDissection.Research.EndpointGeometry.Boundary
-- import hoisted: import PolygonDissection.LeafIncidentRays

/-! # Physical characterization of the fixed flags on a convex polygon -/
namespace PolygonDissection.Research.EndpointGeometry
open Set ProblemStatement CommonEdgeOwners LeafRawPlacement LeafCornerOccurrences LeafPairTransport
open CellOwnerWitness DirectedCells CellAngularFiber LeafTrueEdges LeafRawTargetProfile
noncomputable section

private theorem vector_ne {a b : Plane} (h : a ≠ b) : vector a b ≠ 0 := by
  intro z; apply h; apply Prod.ext
  · exact (sub_eq_zero.mp (congrArg Complex.re z : b.1-a.1 = 0)).symm
  · exact (sub_eq_zero.mp (congrArg Complex.im z : b.2-a.2 = 0)).symm

/-- Two nonzero chords starting on the same oriented ray share a point
strictly inside both, irrespective of their lengths. -/
theorem openSegments_meet {a b c : Plane} (hb : a ≠ b) (hc : a ≠ c)
    (ha : (vector a b).arg = (vector a c).arg) :
    (openSegment ℝ a b ∩ openSegment ℝ a c).Nonempty := by
  let k := ‖vector a c‖ / ‖vector a b‖
  have hk : 0 < k := div_pos (norm_pos_iff.mpr (vector_ne hc)) (norm_pos_iff.mpr (vector_ne hb))
  have ratio := (Complex.arg_eq_arg_iff (vector_ne hb) (vector_ne hc)).mp ha
  rw [← Complex.ofReal_div] at ratio
  have R : c-a = k • (b-a) := by
    apply Prod.ext
    · simpa [vector,k] using (congrArg Complex.re ratio).symm
    · simpa [vector,k] using (congrArg Complex.im ratio).symm
  let u := 1/(2*(1+k))
  have hd : 0 < 2*(1+k) := by linarith
  have hu : 0 < u := div_pos one_pos hd
  have hu' : u < 1 := (div_lt_iff₀ hd).mpr (by linarith)
  have huk : u*k < 1 := by
    dsimp [u]; rw [div_mul_eq_mul_div,one_mul]; exact (div_lt_iff₀ hd).mpr (by linarith)
  rw [openSegment_eq_image',openSegment_eq_image']
  refine ⟨a + u • (c-a),⟨u*k,⟨mul_pos hu hk,huk⟩,?_⟩,⟨u,⟨hu,hu'⟩,rfl⟩⟩
  try dsimp only
  rw [R,mul_smul]

variable {A : Type*} [Fintype A] {X : Set Plane} {P : A → Set Plane}
variable (w : Raw (withExterior X P)) (h : RayUnique w)
local notation "D" => w.data

/-- Oriented from the selected endpoint; the set itself is independent of the bit. -/
def Outer (d : Flag w) := segment ℝ (foot w d) (far w d) ⊆ frontier X

private theorem flag_segment (d : Flag w) :
    segment ℝ (foot w d) (far w d) = segment ℝ (w.edges.p d.1) (w.edges.q d.1) := by
  rcases d with ⟨a,b⟩; cases b
  · rfl
  · exact segment_symm ..

omit [Fintype A] in
private theorem ext_frontier (hx : SimplePolygon X) :
    frontier (withExterior X P none) = frontier X :=
  (exterior_data X hx.1.isClosed (SimplePolygonLocal.simple_polygon_regular_closed X hx)).2.2

theorem outside_outer (hx : SimplePolygon X) (e : Outside w) : Outer w e.val := by
  rw [Outer,flag_segment,← ext_frontier (P := P) hx,← e.property]
  exact (w.edges.edge e.val.1).2.2.2.1

theorem outer_of_same_germ (hx : SimplePolygon X) (conv : Convex ℝ X)
    (closedP : ∀ i, IsClosed (P i)) (cover : (⋃ i, P i) = X)
    (d : Free w) (e : Outside w) (hg : germ w d.val = germ w e.val) : Outer w d.val := by
  have hp := (germ_start w d.val).symm.trans ((congrArg w.data.start hg).trans (germ_start w e.val))
  have ha := (germ_ray w d.val).trans ((congrArg (fun r => (ray D r).arg) hg).trans (germ_ray w e.val).symm)
  have hx' := outside_outer w hx e
  unfold Outer at hx'
  have hn := far_ne w e.val
  rw [← hp] at hx' hn ha
  obtain ⟨z,hz,he⟩ := openSegments_meet (far_ne w d.val) hn ha
  have hF := hx' (openSegment_subset_segment ℝ _ _ he)
  have foot_mem (b : Flag w) (r : ¬Exterior w b) : foot w b ∈ X := by
    rcases b with ⟨x,bit⟩
    obtain ⟨i,hi⟩ : ∃ i, w.edges.owner x = some i := Option.ne_none_iff_exists'.mp r
    have mem : foot w (x,bit) ∈ frontier (withExterior X P (w.edges.owner x)) := by
      cases bit
      · exact (w.edges.edge x).2.1.1
      · exact (w.edges.edge x).2.2.1.1
    rw [hi] at mem
    have sub : P i ⊆ X := cover ▸ subset_iUnion P i
    exact sub ((closedP i).frontier_subset mem)
  have hf : far w d.val ∈ X := by
    obtain ⟨⟨x,bit⟩,prop⟩ := d; cases bit
    · exact foot_mem (x,true) prop.1
    · exact foot_mem (x,false) prop.1
  exact (chord_dichotomy conv (foot_mem _ d.property.1) hf).resolve_right (fun hi => hF.2 (hi hz))

private theorem prev_finish (a : Corner D) :
    w.data.finish (w.data.rho.symm a.val) = w.data.start (w.data.phi.symm a.val) := by
  have eq : w.data.rho.symm a.val = w.data.twin (w.data.phi.symm a.val) := by
    apply w.data.rho.injective
    change w.data.rho (w.data.rho.symm a.val) = w.data.phi (w.data.twin (w.data.twin _))
    rw [Equiv.apply_symm_apply,w.data.twin_involutive,Equiv.apply_symm_apply]
  rw [eq]; exact (w.data.twin_reverse _).2

include h in
/-- A piece chord lying on the host boundary at an exterior true corner
must leave along one of the two raw exterior incidences. -/
theorem outer_has_exterior_germ (hx : SimplePolygon X) {C : Finset Plane} (prof : CornerProfile w C)
    (d : Free w) (hp : foot w d.val ∈ C) (hd : Outer w d.val) :
    ∃ e : Outside w, germ w d.val = germ w e.val := by
  obtain ⟨u,hs,hu⟩ := prof.cover _ hp
  let a : Corner D := ⟨u,(prof.stop u hu).mpr (hs ▸ hp)⟩
  have hseg : LocalPolygonGeometry.edgeSet (w.data.start u) (far w d.val) ⊆
      frontier (withExterior X P u.1) := by
    rw [hs,hu,ext_frontier hx,SimplePolygonLocal.edgeSet_eq_segment]; exact hd
  obtain ⟨c,side,k,hk,h₁,h₂⟩ := LeafIncidentRays.boundary_segment_ray D w.vertices w.exactParams
    w.boundary w.vertex_mem u (far w d.val) (hs ▸ (far_ne w d.val).symm) hseg
  obtain ⟨b,hb⟩ : ∃ b : Bool, w.data.finish (germ w (fromCorner w a b)) = c := by
    rcases side with eq|eq
    · exact ⟨false,by rw [germ_fromCorner]; exact eq.symm⟩
    · exact ⟨true,by rw [germ_fromCorner]; exact (prev_finish w a).trans eq.symm⟩
  let f := fromCorner w a b
  have ha : atCorner w f = (a,b) := (atCorner w).apply_symm_apply _
  have ext : Exterior w f := by rw [Exterior,← corner_owner,ha]; exact hu
  have pt : foot w f = w.data.start u := by rw [← corner_foot,ha]
  have st : w.data.start (germ w f) = w.data.start u := (germ_start w f).trans pt
  change w.data.finish (germ w f) = c at hb
  have ratio : vector (foot w d.val) (far w d.val) = (k : ℂ) * ray D (germ w f) := by
    apply Complex.ext <;> simp [vector,ray,st,hb,← hs] <;> assumption
  refine ⟨⟨f,ext⟩,same_ray w h ((germ_start w d.val).trans (st.trans hs).symm) ?_⟩
  rw [← germ_ray,ratio,Complex.arg_real_mul _ hk]

theorem fixed_iff_corner_outer (hx : SimplePolygon X) (conv : Convex ℝ X)
    (closedP : ∀ i, IsClosed (P i)) (cover : (⋃ i, P i) = X)
    {C : Finset Plane} (prof : CornerProfile w C)
    (sharp : ∀ p ∈ C, AllTrueAt w p) (d : Free w) :
    localJoin w h d = d ↔ foot w d.val ∈ C ∧ Outer w d.val := by
  constructor
  · intro fix
    let a : Leaf (localJoin w h) := ⟨d,fix⟩
    have hp : foot w d.val ∈ C := fixedLabels_point w h prof a ▸ (fixedLabels w h prof a).1.property
    let ext : Outside w := (fixedEquivExterior w h) a
    exact ⟨hp,outer_of_same_germ w hx conv closedP cover d ext (fullJoin_germ w h d.val (sharp _ hp)).symm⟩
  · rintro ⟨hp,hd⟩
    obtain ⟨e,hg⟩ := outer_has_exterior_germ w h hx prof d hp hd
    have ne : d.val ≠ e.val := fun eq => d.property.1 (eq ▸ e.property)
    exact (fixed_iff w h d).mpr (mate_of_germ w h ne (sharp _ hp) hg ▸ e.property)

/-- Host-specific discharge of convexity and the angle hypothesis. -/
theorem triangle_fixed_iff {P : A → Set Plane} (t : Raw (withExterior (triangle unitAreaSide) P))
    (ht : RayUnique t) (pieces : ∀ i, SimplePolygon (P i))
    (cover : (⋃ i, P i) = triangle unitAreaSide)
    (dis : Pairwise (fun i k => Disjoint (interior (P i)) (interior (P k))))
    (d : Free t) : localJoin t ht d = d ↔ foot t d.val ∈ triangleCorners ∧ Outer t d.val := by
  have hx := TargetSimpleTriangle.simple_triangle _ unit_side_pos
  obtain ⟨hc,hr,_,hd⟩ := withExterior_data _ _ hx pieces cover dis
  exact fixed_iff_corner_outer t ht hx (convex_convexHull ℝ _) (fun i => (pieces i).1.isClosed)
    cover (triangle_profile t) (fun p hp => allTrue_of_reflex_exterior t (triangle_profile t)
      hc hr hd hp (fun e he => (triangle_exterior_sector t p e he).2 hp)) d

theorem square_fixed_iff {P : A → Set Plane} (s : Raw (withExterior (square 1) P))
    (hs : RayUnique s) (pieces : ∀ i, SimplePolygon (P i))
    (cover : (⋃ i, P i) = square 1)
    (dis : Pairwise (fun i k => Disjoint (interior (P i)) (interior (P k))))
    (d : Free s) : localJoin s hs d = d ↔ foot s d.val ∈ squareCorners ∧ Outer s d.val := by
  have hx := TargetSimpleSquare.simple_unit_square
  have conv : Convex ℝ (square 1) := by
    rw [TargetSimpleSquare.square_eq_prod]
    exact (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  obtain ⟨hc,hr,_,hd⟩ := withExterior_data _ _ hx pieces cover dis
  exact fixed_iff_corner_outer s hs hx conv (fun i => (pieces i).1.isClosed) cover (square_profile s)
    (fun p hp => allTrue_of_reflex_exterior s (square_profile s) hc hr hd hp
      (fun e he => (square_exterior_sector s p e he).2 hp)) d

end
end PolygonDissection.Research.EndpointGeometry
end

section
-- Source: PolygonDissection/Research/Filling/Domains.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.PolygonDomains

/-! # Both complementary domains of a simple polygonal boundary -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement RowGraph.Secant
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

export RowGraph.Secant (boundary_component domain)

theorem inside (s : SimplePolygon A) : IsConnected (interior A) :=
  domain s.1.isClosed s.2.2 s.2.1 s.1.ne_univ

theorem outside (s : SimplePolygon A) : IsConnected Aᶜ := by
  let V := (interior A)ᶜ
  have t : interior V = Aᶜ := by rw [show V = (interior A)ᶜ from rfl,
    interior_compl,simple_regular _ s]
  have q : frontier V = frontier A := by
    unfold V
    rw [frontier_compl,frontier,interior_interior,
      simple_regular _ s, s.1.isClosed.frontier_eq]
  have b : SimpleBoundary V := by rw [SimpleBoundary,q];exact s.2.2
  rw [← t]
  exact domain isOpen_interior.isClosed_compl b (t.symm ▸ nonempty_compl.mpr s.1.ne_univ)
    (by simpa [V] using s.2.1.ne_empty)

/-- A bounded closed region with interior whose boundary lies on a
simple polygonal boundary is the whole polygon. Neither convexity of
the host nor simplicity of the second boundary is needed. -/
theorem determined (s : SimplePolygon A) (c : IsCompact F)
    (ne : (interior F).Nonempty) (sub : frontier F ⊆ frontier A) : A = F := by
  have avoid : Disjoint Aᶜ (frontier F) :=
    disjoint_compl_left.mono_right (sub.trans s.1.isClosed.frontier_subset)
  have le : F ⊆ A := by
    rcases RegularClosedFromSectors.side_dichotomy F _ c.isClosed (outside s).2 avoid with e|e
    · obtain ⟨x,hx⟩ := nonempty_compl.mpr (s.1.union c).ne_univ
      exact (hx (Or.inr (interior_subset (e fun h => hx (.inl h))))).elim
    exact compl_subset_compl.mp e
  have ii : interior A ⊆ interior F := by
    apply (inside s).2.subset_of_closure_inter_subset isOpen_interior
    · obtain ⟨x,hx⟩ := ne
      exact ⟨x,interior_mono le hx,hx⟩
    rintro x ⟨l,r⟩
    by_contra miss
    exact (sub ⟨closure_mono interior_subset l,miss⟩).2 r
  refine Subset.antisymm ?_ le
  rw [← simple_regular _ s]
  exact closure_minimal (ii.trans interior_subset) c.isClosed

theorem interior_piece (s : SimplePolygon A) : InteriorConnectedPolygon A := by
  have c := inside s
  refine ⟨⟨s.1,simple_regular _ s ▸ c.closure,s.2.1,?_⟩,c⟩
  obtain ⟨n,_,v,_,eq,_⟩ := s.2.2
  exact ⟨n,v,fun i => v (ProblemStatement.next i),eq⟩

end
end PolygonDissection.Research.Filling
end

section
-- Source: PolygonDissection/Research/Filling/Trace.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Incidence
-- import hoisted: import PolygonDissection.InteriorScopeBands
-- import hoisted: import PolygonDissection.Research.RowGraph.PolygonDomains

/-! # Local traces on a finite straight-line graph

A chamber approaching a straight part of the boundary fills a
half-disc. The same fact rules out terminal vertices and rules
out three complementary domains approaching a point of an edge.
-/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope RowGraph.Secant CellOrientation Filter
open scoped Classical Topology
noncomputable section

variable {U V F S : Set Plane} {a b p x y : Plane}

theorem near_star (D : SegmentGraph S) (p : Plane) :
    ∀ᶠ y in nhds p, y ∈ S → y = p ∨ ∃ a b, D.graph.Adj a b ∧
      p ∈ segment ℝ a.val b.val ∧ y ∈ segment ℝ a.val b.val := by
  have g := RowGraph.Incidence.near
    (locallyFinite_of_finite fun q : D.verts × D.verts => segment ℝ q.1.val q.2.val)
    (fun _ => by rw [← SimplePolygonLocal.edgeSet_eq_segment]
                 exact LocalPolygonGeometry.edgeSet_isClosed ..) p
  have k := RowGraph.Incidence.near (locallyFinite_of_finite fun q : D.verts => {q.val})
    (fun _ => isClosed_singleton) p
  filter_upwards [g,k] with y h z m
  rcases D.support.subset m with v|e
  · exact Or.inl (Eq.symm (z ⟨y,v⟩ rfl))
  obtain ⟨i,e⟩ := mem_iUnion.mp e
  obtain ⟨j,e⟩ := mem_iUnion.mp e
  obtain ⟨ij,e⟩ := mem_iUnion.mp e
  exact Or.inr ⟨i,j,ij,h (i,j) e,e⟩

theorem local_line (D : SegmentGraph S) (m : p ∈ S) (v : p ∉ D.verts) :
    ∃ a b : Plane, a ≠ b ∧ ∀ᶠ y in nhds p, y ∈ S → y ∈ segment ℝ a b := by
  obtain ⟨a,k⟩ := mem_iUnion.mp ((D.support.subset m).resolve_left v)
  obtain ⟨b,k⟩ := mem_iUnion.mp k
  obtain ⟨ab,k⟩ := mem_iUnion.mp k
  refine ⟨a,b,fun e => ab.ne (Subtype.ext e),?_⟩
  filter_upwards [near_star D p] with y h z
  rcases h z with rfl|⟨i,j,f,u,t⟩
  · exact k
  rcases D.embedded ab f p ⟨k,u⟩ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨e,_⟩
  · exact t
  · rwa [segment_symm]
  exact (v (e.elim (fun h => h.symm ▸ a.property) (fun h => h.symm ▸ b.property))).elim

theorem touches (op : IsOpen U) (n : a ≠ b) (m : p ∈ closure U)
    (edge : ∀ᶠ y in nhds p, y ∈ frontier U → y ∈ segment ℝ a b) :
    ∃ l, HalfGerm U a b l p := by
  obtain ⟨r,g,h⟩ := Metric.mem_nhds_iff.mp edge
  apply HalfGerm.either op n m
  apply local_flank op g
  rw [SimplePolygonLocal.edgeSet_eq_segment]
  exact fun _ z => h z.1 z.2

theorem no_endpoint (reg : core F = F) (pF : p ∈ frontier F) (n : p ≠ b)
    (only : ∀ᶠ y in nhds p, y ∈ frontier F → y ∈ segment ℝ p b) : False := by
  have cl : IsClosed F := reg ▸ (show IsClosed (core F) from isClosed_closure)
  have inF := pF.1
  rw [cl.closure_eq,← reg] at inF
  obtain ⟨l,u⟩ := touches isOpen_interior n inF (only.mono fun _ h e =>
    h (frontier_interior_subset e))
  obtain ⟨k,v⟩ := touches cl.isOpen_compl n (frontier_eq_closure_inter_closure.subset pF).2
    (by rwa [frontier_compl])
  have full : ∀ᶠ y in nhds p, signedLine p b y = 0 → y ∈ segment ℝ p b := by
    filter_upwards [only,u.both_ways n,v.both_ways n] with y h s t m
    exact h (frontier_eq_closure_inter_closure.symm.subset
      ⟨closure_mono interior_subset (s m),t m⟩)
  let f := AffineMap.lineMap (k := ℝ) p b
  have c : Continuous f := by
    change Continuous (fun t : ℝ => AffineMap.lineMap p b t)
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have g : Tendsto f (nhdsWithin (0:ℝ) (Iio 0)) (nhds p) :=
    (show f 0 = p by simp [f]) ▸ c.continuousWithinAt
  obtain ⟨t,h,(lt : t < 0)⟩ := ((g.eventually full).and self_mem_nhdsWithin).exists
  rw [segment_eq_image_lineMap,(AffineMap.lineMap_injective ℝ n).mem_set_image] at h
  exact not_le.mpr lt (h (by
    simp [f,AffineMap.lineMap_apply_module,signedLine,AffineSectorTransport.det]
    ring)).1

theorem other_neighbor (reg : core F = F) (D : SegmentGraph (frontier F)) (p skip : D.verts) :
    ∃ q, D.graph.Adj p q ∧ q ≠ skip := by
  by_contra! no
  obtain ⟨b,n,e⟩ : ∃ b : Plane, p.val ≠ b ∧ ∀ q, D.graph.Adj p q → q.val = b := by
    by_cases t : p = skip
    · obtain ⟨b,h⟩ := exists_ne p.val
      exact ⟨b,h.symm,fun q a => (a.ne (t.trans (no _ a).symm)).elim⟩
    exact ⟨skip,fun h => t (Subtype.ext h),fun _ a => congrArg Subtype.val (no _ a)⟩
  apply no_endpoint reg (D.support.symm.subset (Or.inl p.property)) n
  filter_upwards [near_star D p.val] with y h m
  rcases h m with rfl|⟨i,j,ij,t,w⟩
  · exact left_mem_segment ..
  rcases D.proper ij t with rfl|rfl
  · rwa [← e _ ij]
  rwa [← e _ ij.symm,segment_symm]

/-- A single convex patch of the interior meets *all* the open
subsets approaching a generic point of its boundary. -/
theorem shared_patch (D : SegmentGraph (frontier F)) (cl : IsClosed F)
    (fr : p ∈ frontier F) (v : p ∉ D.verts)
    (up : p ∈ closure (interior F)) :
    ∃ C ⊆ interior F, Convex ℝ C ∧
      ∀ U ⊆ interior F, IsOpen U → p ∈ closure U → (U ∩ C).Nonempty := by
  obtain ⟨a,b,n,t⟩ := local_line D fr v
  have m := mem_of_mem_nhds t fr
  rw [← SimplePolygonLocal.edgeSet_eq_segment] at m
  obtain ⟨i,s⟩ := touches isOpen_interior n up (t.mono fun _ h g => h (frontier_interior_subset g))
  obtain ⟨j,w⟩ := touches cl.isOpen_compl n (frontier_eq_closure_inter_closure.subset fr).2
    (by rwa [frontier_compl])
  have ne : i ≠ j := by
    rintro rfl
    exact s.disjoint w n m (disjoint_compl_right.mono_left interior_subset)
  obtain ⟨r,k,h⟩ := Metric.mem_nhds_iff.mp s
  refine ⟨Metric.ball p r ∩ flank a b i,fun _ z => h z.1 z.2,
    (convex_ball ..).inter (flank_convex ..),?_⟩
  intro U sub o hp
  by_contra no
  have empty (l) : HalfGerm Uᶜ a b l p := by
    by_cases e : l = j
    · exact e.symm ▸ (show HalfGerm Uᶜ a b j p from Eventually.mono w
        fun _ y z g => y z (interior_subset (sub g)))
    rw [show l = i from (Bool.eq_not_of_ne e).trans (Bool.eq_not_of_ne ne).symm]
    filter_upwards [Metric.ball_mem_nhds p k] with y q u g
    exact no ⟨y,g,q,u⟩
  obtain ⟨l,z⟩ := HalfGerm.either o n hp (fun l => .inr (empty l))
  exact z.disjoint (empty l) n m disjoint_compl_right

end
end PolygonDissection.Research.Filling
end

section
-- Source: PolygonDissection/Research/RowGraph/AngularConnectivity.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Banks
-- import hoisted: import PolygonDissection.Research.RowGraph.FaceSum

/-! # Rotation and connectivity from the order of outgoing rays -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open DirectedCells CellIncidence CellEdgeGraph CellAngularFiber
open LeafAngleSupply LeafIncidentRays DirectedAngle Aligned
open scoped Classical BigOperators Real
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
  (D : Data n v s Q) (V : Finset Plane)
  (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
  (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
  (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
    (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
    (x = v i l ∨ x = v i (ProblemStatement.next l)))
  (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
    edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
  (mem : ∀ i k, v i k ∈ V)
  (hd : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j)))

include hn hv hb hs hex mem hd

open Filter Topology Set

omit hn hv hb hs hex mem in
/-- The owner of a repeated angular germ is unique. The angle of
the germ may be the cut angle π or the outgoing argument itself. -/
theorem same_germ {p : Plane} {a b : Fiber D p} {g : ℝ → ℝ → Plane}
    (ha : ∀ᶠ r in nhdsWithin (0:ℝ) (Ioi 0), ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0),
      g r t ∈ interior (Q a.val.1))
    (hb' : ∀ᶠ r in nhdsWithin (0:ℝ) (Ioi 0), ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0),
      g r t ∈ interior (Q b.val.1)) : a = b := by
  obtain ⟨r,f,k⟩ := (ha.and hb').exists
  obtain ⟨ε,l,t⟩ := (f.and k).exists
  apply Subtype.ext
  exact CellKernelCount.same_start_owner D _ _ (a.property.trans b.property.symm)
    (Classical.byContradiction fun h => Set.disjoint_left.mp (hd h) l t)

/-- Test just after each outgoing argument. -/
theorem ray_injective (p : Plane) : Function.Injective (angleKey D p) := by
  intro a b e
  have test (i : Fiber D p) : ∀ᶠ r in nhdsWithin (0:ℝ) (Ioi 0), ∀ᶠ s in nhdsWithin (0:ℝ) (Ioi 0),
      CellAngularCircle.circlePoint p (ray D i.val) r s ∈ interior (Q i.val.1) := by
    have bank := side_bank true (cell_left D V hn hv hb hs hex mem i.val)
    rw [if_pos rfl] at bank
    have t := bank.sweep (D.nondegenerate i.val.1 i.val.2)
    change ∀ᶠ r in nhdsWithin (0:ℝ) (Ioi 0), ∀ᶠ s in nhdsWithin (0:ℝ) (Ioi 0),
      CellAngularCircle.circlePoint (D.start i.val) (ray D i.val) r s ∈ interior (Q i.val.1) at t
    rw [i.property] at t
    exact t
  have u := test a
  unfold CellAngularCircle.circlePoint at u
  change (ray D a.val).arg = (ray D b.val).arg at e
  rw [e] at u
  exact same_germ D hd (g := CellAngularCircle.circlePoint p (ray D b.val)) u (test b)

/-- The only nonincreasing step of the local permutation, if
present, belongs to the owner immediately below the negative axis.
No assumption that the closed faces are regular is used. -/
theorem unique_descent (p : Plane) (a b : Fiber D p)
    (ha : angleKey D p (ccw D p a) ≤ angleKey D p a)
    (hb' : angleKey D p (ccw D p b) ≤ angleKey D p b) : a = b := by
  have inj := ray_injective D V hn hv hb hs hex mem hd p
  have g (i : Fiber D p) (h : angleKey D p (ccw D p i) ≤ angleKey D p i) :=
    wrap_germ D V hn hv hb hs hex mem i.val (h.lt_of_ne (inj.ne (ccw_ne D p i)))
  have u := g a ha
  have v := g b hb'
  rw [a.property] at u
  rw [b.property] at v
  exact same_germ D hd (g := below p) u v

/-- One complete turn by telescoping the arguments. -/
theorem angle_sum (p : Plane) [Fintype (Fiber D p)] [Nonempty (Fiber D p)] :
    ∑ d : Fiber D p, sectorAngle D p d = 2 * π := by
  let k := angleKey D p
  let σ := ccw D p
  have inj := ray_injective D V hn hv hb hs hex mem hd p
  obtain ⟨m,_,peak⟩ := Finset.exists_max_image Finset.univ k Finset.univ_nonempty
  have h := peak (σ m) (Finset.mem_univ _)
  have iff (d) : k (σ d) < k d ↔ d = m :=
    ⟨fun a => unique_descent D V hn hv hb hs hex mem hd p d m a.le h,
     fun e => e.symm ▸ h.lt_of_ne (inj.ne (ccw_ne D p m))⟩
  have perm : Function.Bijective σ := Finite.injective_iff_bijective.mp fun i j e =>
    Subtype.ext (D.rho.symm.injective (congrArg Subtype.val e))
  change (∑ d, (k (σ d) - k d + if k (σ d) < k d then 2*π else 0)) = _
  simp only [iff,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [show ∑ d, k (σ d) = ∑ d, k d from Equiv.sum_comp (Equiv.ofBijective σ perm) k,
    sub_self,zero_add]
  rw [Finset.sum_eq_single m,if_pos rfl]
  · intro i _ e
    exact if_neg e
  simp

/-- The same descent forces every invariant of the rotation to be constant. -/
theorem rotation (a b : Occurrence n s) (e : D.start a = D.start b) :
    ∃ m : ℕ, (D.rho : Occurrence n s → Occurrence n s)^[m] a = b := by
  let p := D.start b
  have along := constant_of_one_descent (ccw D p) (angleKey D p)
    (unique_descent D V hn hv hb hs hex mem hd p)
    (fun i => D.rho.SameCycle a i.val) (fun _ => propext Equiv.Perm.sameCycle_inv_apply_right)
    ⟨a,e⟩ ⟨b,rfl⟩
  obtain ⟨m,_,h⟩ := (along.mp (.refl _ _)).exists_pow_eq'
  exact ⟨m,by rwa [Equiv.Perm.coe_pow] at h⟩

/-- Every invariant label class touches a negatively oriented
face. At its lowest, leftmost point take the last ray in argument
order. Its sector wraps through the cut. -/
theorem negative {Y : Type*} (L : Plane → Y)
    (step : ∀ d, L (D.start d) = L (D.finish d)) (d : Occurrence n s) :
    ∃ j, curvatureSum D j = -(2 * π) ∧ ∃ y, L (D.start d) = L (D.start ⟨j,y⟩) := by
  let U := {t // L (D.start d) = L (D.start t)}
  letI : Nonempty U := ⟨⟨d,rfl⟩⟩
  obtain ⟨t,m⟩ := Simple.support (fun t : U => coord (D.start t.val))
  let p := D.start t.val
  have inj := ray_injective D V hn hv hb hs hex mem hd p
  obtain ⟨⟨⟨j,y⟩,hy⟩,_,maximal⟩ := Finset.exists_max_image Finset.univ (angleKey D p)
    ⟨⟨t.val,rfl⟩,Finset.mem_univ _⟩
  let z : Fiber D p := ⟨⟨j,y⟩,hy⟩
  have lt : (ray D (D.twin (D.phi.symm ⟨j,y⟩))).arg < (ray D ⟨j,y⟩).arg :=
    (maximal (ccw D p z) (Finset.mem_univ _)).lt_of_ne (inj.ne (ccw_ne D p z))
  have same : L (D.start d) = L (D.start ⟨j,y⟩) := t.property.trans (congrArg L hy.symm)
  refine ⟨j,?_,y,same⟩
  rw [sign_at D V hn hv hs hex mem j y ?_,if_pos lt]
  intro x
  unfold vertices
  rw [hy]
  exact m ⟨⟨j,x⟩,same.trans (face_vertex_label D L step j y x)⟩

/-- If only one face may be unbounded it must turn clockwise
and the cell graph must be connected. Neither statement requires
a choice of coordinates for the host or a global interior model. -/
theorem outside_connected (i : I) (compact : ∀ j, j ≠ i → IsCompact (Q j)) :
    curvatureSum D i = -(2 * π) ∧
    ∀ a b : Occurrence n s, Relation.ReflTransGen
      (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q) (D.start a) (D.start b) := by
  have touch (L : Plane → Prop) (step : ∀ d, L (D.start d) = L (D.finish d)) (d) :
      curvatureSum D i = -(2 * π) ∧ ∃ x, L (D.start d) = L (D.start ⟨i,x⟩) := by
    obtain ⟨j,t,h⟩ := negative D V hn hv hb hs hex mem hd L step d
    by_cases e : j = i
    · subst j
      exact ⟨t,h⟩
    rw [bounded D V hn hv hb hs hex mem j (compact j e)] at t
    linarith [Real.pi_pos]
  obtain ⟨y⟩ := face_nonempty D V hn hb hex mem i
  refine ⟨(touch (fun _ => True) (fun _ => rfl) ⟨i,y⟩).1,fun a b => ?_⟩
  let L (x : Plane) := Relation.ReflTransGen
    (fun p q : Plane => ∃ d, D.start d = p ∧ D.finish d = q) (D.start a) x
  have step (d) : L (D.start d) = L (D.finish d) := propext
    ⟨fun h => h.tail ⟨d,rfl,rfl⟩,
     fun h => h.tail ⟨D.twin d,(D.twin_reverse d).1,(D.twin_reverse d).2⟩⟩
  obtain ⟨x,hx⟩ := (touch L step a).2
  obtain ⟨z,hz⟩ := (touch L step b).2
  change L (D.start b)
  rw [hz,← face_vertex_label D L step i x z,← hx]

end
end PolygonDissection.Research.RowGraph.Secant
end

section
-- Source: PolygonDissection/Research/RowGraph/ChordAngles.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.RegularFrame

/-! # Inscribed angles from squared unit directions

Squaring the direction removes both choices of orientation.
No choice of an argument for the radius and no assumption on
the order of three vertices around the circle are needed.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}

open CellOrientation EndpointGeometry

theorem square_dir (z : ℂ) : dir z ^ 2 * conj z = z := by
  calc
    _ = dir z * (dir z * conj (((‖z‖ : ℂ)) * dir z)) := by rw [norm_dir_mul,pow_two,mul_assoc]
    _ = (‖z‖ : ℂ) * dir z * (conj (dir z) * dir z) := by
      rw [map_mul,Complex.conj_ofReal]; ring
    _ = z := by rw [unit_cancel (norm_dir _),mul_one,norm_dir_mul]

theorem chord_direction {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ne : v ≠ u) (a : ℂ) :
    dir (a * (v-u)) ^ 2 * conj a = -(a * u * v) := by
  apply mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr ne))
  rw [mul_assoc,← map_mul,square_dir,map_sub]
  linear_combination a*u*(unit_cancel hv) - a*v*(unit_cancel hu)

theorem direction_power (c a : ℂ) (i j : Fin n)
    (ne : vertex c a n i ≠ vertex c a n j) :
    (dir (vector (vertex c a n i) (vertex c a n j)) ^ 2) ^ n * conj a ^ n = (-a)^n := by
  have neq : step n ^ j.val ≠ step n ^ i.val := by
    intro e
    exact ne (by rw [vertex,vertex,radial,radial,e])
  have each (r : ℕ) : (step n ^ r) ^ n = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,(step_primitive (Nat.zero_lt_of_lt i.isLt)).pow_eq_one,one_pow]
  rw [vector_diff,vertex,vertex,coord_pt,coord_pt,add_sub_add_left_eq_sub,radial,radial,
    ← mul_sub,← mul_pow,chord_direction (unit_power ..) (unit_power ..) neq]
  simp only [← neg_mul, mul_pow, each, mul_one]

theorem integral_turn {t : ℝ} (eq : (rot t ^ 2) ^ n = 1) :
    ∃ z : ℤ, (n : ℝ) * (t / π) = z := by
  have h : rot (n * (t + t)) = 1 := by
    rw [pow_two,← rot_add] at eq
    simpa only [rot,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_nat_mul] using eq
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨z,?_⟩
  have e := congrArg Complex.im hz
  norm_num [Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.intCast_im,Complex.intCast_re] at e
  rw [← mul_div_assoc,div_eq_iff Real.pi_ne_zero]
  linarith

theorem inscribed (ha : a ≠ 0) (i j k : Fin n)
    (hj : vertex c a n i ≠ vertex c a n j) (hk : vertex c a n i ≠ vertex c a n k) :
    ∃ z : ℤ, (n:ℝ) * (DirectedAngle.turn (vector (vertex c a n i) (vertex c a n j))
      (vector (vertex c a n i) (vertex c a n k)) / π) = z := by
  apply integral_turn
  apply mul_right_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr ha))
  rw [one_mul,← direction_power c a i j hj,← mul_assoc,← mul_pow,← mul_pow _ _ 2,dir_turn]
  exact (direction_power c a i k hk).trans (direction_power c a i j hj).symm

end
end PolygonDissection.Research.RowGraph.RegularHull
end

section
-- Source: PolygonDissection/Research/RowGraph/EdgeContacts.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Incidence
-- import hoisted: import PolygonDissection.Research.RowGraph.PolygonDomains

/-! # Two owners off the vertices, without a common chart for all the faces -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open CellOrientation Set DirectedCells CellIncidence CellEdgeGraph CellAngularFiber CellAngleArc CellAngularCircle
open LeafAngleSupply LeafIncidentRays DirectedAngle Aligned
open scoped Classical BigOperators Real
noncomputable section

variable {I : Type*} {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
  {V : Finset Plane}
  (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
  (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
  (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
    (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
    (x = v i l ∨ x = v i (ProblemStatement.next l)))
  (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
    edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
  (mem : ∀ i k, v i k ∈ V)
  (hc : ∀ i, IsClosed (Q i)) (hr : ∀ i, closure (interior (Q i)) = Q i)
  (hd : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j)))

include hn hv hb hs hc hr

theorem straight_germ (i : I) (x : Plane) (miss : ∀ k, x ≠ v i k) (m : x ∈ frontier (Q i)) :
    ∃ u : ℂ, u ≠ 0 ∧ LeftGerm (Q i) x u := by
  obtain ⟨k,h⟩ := mem_iUnion.mp ((hb i) ▸ m : x ∈ ⋃ k, ProblemStatement.edge (v i) k)
  rw [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment] at h
  have e := on_line h
  obtain ⟨t,lt,rfl⟩ := h
  have a : 0 < t := lt.1.lt_of_ne (fun s => miss k (by simp [← s,edgePoint]))
  have b : t < 1 := lt.2.lt_of_ne (fun s => miss (ProblemStatement.next k) (by simp [s,edgePoint]))
  obtain ⟨_,w⟩ := orientation _ _ (hn i) (hv i) (hb i) (hs i) (hc i) (hr i)
  exact germ (w k t a b) e ((hv i).ne (SimplePolygonLocal.next_ne_self (hn i) k).symm)

include hd mem

/-- The index set need not be finite and the polygons need not cover. -/
theorem at_most_two (x : Plane) (miss : x ∉ V) (i j k : I) (e : i ≠ j)
    (a : x ∈ Q i) (b : x ∈ Q j) (c : x ∈ Q k) : k = i ∨ k = j := by
  by_contra! ne
  have g (l : I) := straight_germ hn hv hb hs hc hr l x (fun u h => miss (h.symm ▸ mem l u))
  obtain ⟨_,u,p⟩ := g i (overlap_boundary hc hr hd e a b)
  obtain ⟨_,v,q⟩ := g j (overlap_boundary hc hr hd e.symm b a)
  obtain ⟨_,w,r⟩ := g k (overlap_boundary hc hr hd ne.1 c a)
  exact no_three p q r u v w (hd e) (hd ne.1.symm) (hd ne.2.symm)

variable [Finite I] (cover : (⋃ i, Q i) = univ)
include cover

theorem coowner (i) (x : Plane) (miss : x ∉ V) (a : x ∈ frontier (Q i)) :
    ∃ j, i ≠ j ∧ ∀ l, x ∈ frontier (Q l) ↔ l = i ∨ l = j := by
  let S := ⋃ j : {j // j ≠ i}, Q j.val
  have closed : IsClosed S := isClosed_iUnion_of_finite fun j => hc _
  have sub : (Q i)ᶜ ⊆ S := by
    intro y hy
    obtain ⟨j,m⟩ := mem_iUnion.mp (show y ∈ ⋃ j, Q j by rw [cover]; trivial)
    exact mem_iUnion.mpr ⟨⟨j,fun e => hy (e ▸ m)⟩,m⟩
  obtain ⟨⟨j,e⟩,b⟩ := mem_iUnion.mp (show x ∈ S from closure_minimal sub closed
    ((show x ∈ closure (Q i) ∩ closure (Q i)ᶜ by rwa [← frontier_eq_closure_inter_closure]).2))
  have h := (hc i).frontier_subset a
  refine ⟨j,e.symm,fun l => ⟨fun m => at_most_two hn hv hb hs mem hc hr hd x miss
    i j l e.symm h b ((hc l).frontier_subset m),?_⟩⟩
  rintro (rfl|rfl)
  · exact a
  exact overlap_boundary hc hr hd e b h

theorem owners (i) (x : Plane) (miss : x ∉ V) (a : x ∈ frontier (Q i)) :
    ∃ j k, j ≠ k ∧ ∀ l, x ∈ frontier (Q l) ↔ l = j ∨ l = k :=
  ⟨i,coowner hn hv hb hs mem hc hr hd cover i x miss a⟩

include hex in
/-- Subdivide at all vertices of all polygons. A finite closed cover
argument propagates the unique opposite face along the open cell. -/
theorem twins : ∃ t : Occurrence n s → Occurrence n s, Function.Involutive t ∧
    ∀ d, t d ≠ d ∧ occurrenceSet v s (t d) = occurrenceSet v s d ∧ (t d).1 ≠ d.1 := by
  have top (d : Occurrence n s) := cell_topology V _ _ _ (hex d.1 d.2.1) d.2.2
  refine Incidence.twins (V : Set Plane) (occurrenceSet v s) Sigma.fst (locallyFinite_of_finite _)
    (fun d => (top d).2.1) (fun d => (top d).2.2.1) (fun d => (top d).2.2.2) ?_
  rintro d x ⟨m,miss⟩
  obtain ⟨j,dj,c⟩ := coowner hn hv hb hs mem hc hr hd cover d.1 x miss (cell_boundary V hb hex d m)
  obtain ⟨e,ej,u⟩ := LocalRotationCover.boundary_cell_cover Q n v s V hb hex mem j x
    ((c j).mpr (.inr rfl))
  refine ⟨e,fun h => dj (h.symm.trans ej),u,fun k v => ?_⟩
  exact ((c _).mp (cell_boundary V hb hex k v)).imp
    (fun r => same_owner_eq V hn hv hs hex mem k d r x miss v m)
    (fun r => same_owner_eq V hn hv hs hex mem k e (r.trans ej.symm) x miss v u)

end
end PolygonDissection.Research.RowGraph.Secant
end

section
-- Source: PolygonDissection/Research/RowGraph/RationalTurns.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.Scale
-- import hoisted: import Mathlib.Data.ZMod.Units

/-! # Simultaneous separation from every rational turn

Use a finite conductor for each element. Equality with a union is
proved by the universal property of a field containing every turn,
without taking a compatible tower of Galois automorphisms.
-/
namespace PolygonDissection.Research.RowGraph
open Aligned
open scoped ComplexConjugate Real Classical
noncomputable section
namespace Conjugates
open UnitSigns
variable {m n s d : ℕ}

theorem allowed_dvd {A : Subfield ℝ} (h : 0 < d) (dv : m ∣ d)
    (ok : 2 / (d:ℝ) ∈ allowed A) : 2 / (m:ℝ) ∈ allowed A := by
  obtain ⟨k,rfl⟩ := dv
  have hk : 0 < k := Nat.pos_of_mul_pos_left h
  have hm : 0 < m := Nat.pos_of_mul_pos_right h
  convert (allowed A).nsmul_mem ok k using 1
  rw [nsmul_eq_mul,Nat.cast_mul]
  field_simp <;> ring

def turnField : Subfield ℝ where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ ∀ A : Subfield ℝ, 2/(d:ℝ) ∈ allowed A → x ∈ A}
  add_mem' := by
    rintro x y ⟨a,p,h⟩ ⟨b,q,k⟩
    have pq := Nat.mul_pos p q
    exact ⟨a*b,pq,fun A t => A.add_mem (h A (allowed_dvd pq (dvd_mul_right a b) t))
      (k A (allowed_dvd pq (dvd_mul_left b a) t))⟩
  mul_mem' := by
    rintro x y ⟨a,p,h⟩ ⟨b,q,k⟩
    have pq := Nat.mul_pos p q
    exact ⟨a*b,pq,fun A t => A.mul_mem (h A (allowed_dvd pq (dvd_mul_right a b) t))
      (k A (allowed_dvd pq (dvd_mul_left b a) t))⟩
  zero_mem' := ⟨1,one_pos,fun A _ => A.zero_mem⟩
  one_mem' := ⟨1,one_pos,fun A _ => A.one_mem⟩
  neg_mem' := by
    rintro x ⟨d,p,h⟩
    exact ⟨d,p,fun A t => A.neg_mem (h A t)⟩
  inv_mem' := by
    rintro x ⟨d,p,h⟩
    exact ⟨d,p,fun A t => A.inv_mem (h A t)⟩

theorem base_turn (h : 0 < d) : 2/(d:ℝ) ∈ allowed turnField :=
  ⟨⟨d,h,fun _ t => t.1⟩,⟨d,h,fun _ t => t.2⟩⟩

theorem rational_turn (r : ℚ) : (r : ℝ) ∈ allowed turnField := by
  have h := base_turn (Nat.mul_pos (by decide : 0 < 2) r.den_pos)
  convert (allowed turnField).zsmul_mem h r.num using 1
  rw [zsmul_eq_mul,Rat.cast_def]
  push_cast
  field_simp <;> ring

theorem unit_lift (p : 0 < d) (dv : n ∣ d) (u : s.Coprime n) :
    ∃ l, Nat.Coprime l d ∧ l ≡ s [MOD n] := by
  letI : NeZero d := ⟨p.ne'⟩
  let h := (ZMod.isUnit_iff_coprime _ _).mpr u
  obtain ⟨k,hk⟩ := ZMod.unitsMap_surjective dv h.unit
  rw [ZMod.unitsMap_def,← Units.val_inj,Units.coe_map,IsUnit.unit_spec,MonoidHom.coe_coe] at hk
  refine ⟨(k.val : ZMod d).val,(ZMod.isUnit_iff_coprime _ _).mp ?_,?_⟩
  · rw [ZMod.natCast_zmod_val]
    exact k.isUnit
  rw [← ZMod.natCast_eq_natCast_iff,← hk,ZMod.natCast_val,ZMod.castHom_apply]

theorem turnField_le (A : Subfield ℝ) (h : ∀ r : ℚ, (r:ℝ) ∈ allowed A) :
    turnField ≤ A := by
  rintro x ⟨d,_,t⟩
  exact t A (by simpa using h (2/d))

/-- A finite-conductor element could be transported along an embedding
with the original opposite signs. No such element squares to the
ratio forced by the two hosts. -/
theorem turn_separation (hm : 3 ≤ m) (hn : 3 ≤ n) (co : s.Coprime (4*(m*n)))
    (diff : ¬(Upper m s ↔ Upper n s)) {r : ℝ}
    (area : m * Aligned.slope (step m) = n * Aligned.slope (step n) * r^2) :
    r ∉ turnField := by
  rintro ⟨d,p,t⟩
  let N := 4*(m*n)*d
  have pos : 0 < N := by unfold N; positivity
  have dv : 4*(m*n) ∣ N := dvd_mul_right _ _
  have dm : m ∣ 4*(m*n) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have dn : n ∣ 4*(m*n) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨k,unit,same⟩ := unit_lift pos dv co
  obtain ⟨E,inst,i,j,z⟩ := pair pos unit
  have a := z.reduce pos (dm.trans dv)
  have b := z.reduce pos (dn.trans dv)
  have g := z.reduce pos ((dvd_mul_right 4 (m*n)).trans dv)
  rw [step_four] at g
  obtain ⟨ε,sign,hi⟩ := g.fourth
  have u := z.reduce pos (show d ∣ N from dvd_mul_left _ _)
  have h := t (realImage i j) (Links.real_turn sign hi u (unit_power _ _))
  obtain ⟨x,c⟩ := mem_real.mp h
  have neq : ¬(Upper m k ↔ Upper n k) := fun h => diff
    ((upper_invariant (same.of_dvd dm)).symm.trans (h.trans (upper_invariant (same.of_dvd dn))))
  exact opposite hm hn (unit.of_dvd_right (dm.trans dv)) (unit.of_dvd_right (dn.trans dv))
    neq x (area_conjugate sign hi a b c area)

theorem outside_of_lt (hm : 3 ≤ m) (lt : m < n) (a : ¬ (m = 3 ∧ n = 6))
    (b : ¬ (m = 4 ∧ n = 12)) {r : ℝ}
    (area : m * Aligned.slope (step m) = n * Aligned.slope (step n) * r^2) :
    r ∉ turnField := by
  obtain ⟨s,co,diff⟩ := ((classification hm lt).resolve_left a).resolve_left b
  exact turn_separation hm (by omega) co diff area

theorem root_three : Real.sqrt 3 ∈ turnField := by
  have r := ((allowed_iff _ _).mp (rational_turn (1/6))).1
  rw [show ((↑((1:ℚ)/6) : ℝ) * π) = π/6 by norm_num;ring,Real.cos_pi_div_six] at r
  simpa using turnField.add_mem r r

theorem root_two : Real.sqrt 2 ∈ turnField := by
  have r := ((allowed_iff _ _).mp (rational_turn (1/4))).1
  rw [show ((↑((1:ℚ)/4) : ℝ) * π) = π/4 by norm_num;ring,Real.cos_pi_div_four] at r
  simpa using turnField.add_mem r r

theorem absorb_root {c r : ℝ} (hc : c ∈ turnField) (sq : (c*r)^2 = 2) :
    r ∈ turnField := by
  have ne : c ≠ 0 := by rintro rfl; norm_num at sq
  have k : c*r ∈ turnField := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (sq.trans (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)).symm) with h|h
    · rw [h]; exact root_two
    rw [h]; exact turnField.neg_mem root_two
  simpa only [mul_div_cancel_left₀ _ ne] using turnField.div_mem k hc

/-- Exact exceptions to separation by the field of rational turns. -/
theorem turnField_iff (hm : 3 ≤ m) (lt : m < n) {r : ℝ}
    (area : m * Aligned.slope (step m) = n * Aligned.slope (step n) * r^2) :
    r ∈ turnField ↔ (m = 3 ∧ n = 6) ∨ (m = 4 ∧ n = 12) := by
  constructor
  · intro h
    by_contra! no
    exact outside_of_lt hm lt (by tauto) (by tauto) area h
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · have two : (2:ℝ) ∈ turnField := by simpa using SubfieldClass.ratCast_mem turnField (2:ℚ)
    exact absorb_root (turnField.mul_mem two root_three) (three_six (by simpa using area))
  have three : (3:ℝ) ∈ turnField := by simpa using SubfieldClass.ratCast_mem turnField (3:ℚ)
  exact absorb_root (turnField.add_mem three root_three) (four_twelve (by simpa using area))

end Conjugates
end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/SideSupport.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import Mathlib.Analysis.Convex.Extreme
-- import hoisted: import Mathlib.Analysis.InnerProductSpace.Convex
-- import hoisted: import PolygonDissection.Research.RowGraph.RegularFrame

/-! # A supporting line through adjacent roots on the unit circle

The two largest projections onto distinct radii have sum at most
one plus the cosine of a step. For adjacent radii the sum,
normalized to one, is the wall functional. Its expression in
the first frame also gives barycentric coordinates on the side.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}


theorem cos_le {k : ℕ} (lo : 1 ≤ k) (hi : k < n) :
    (step n ^ k).re ≤ (step n).re := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have le : (1:ℝ) ≤ k := by exact_mod_cast lo
  have upper : (k:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
  rw [step_pow,step,re_rot,re_rot,← sub_nonpos,Real.cos_sub_cos]
  have h (t : ℝ) (pos : 0 ≤ t) (bound : t ≤ n) : 0 ≤ Real.sin (t / n * π) := by
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (mul_le_of_le_one_left Real.pi_pos.le ((div_le_one hn).mpr bound))
  rw [show (2 * (k:ℝ) / n * π + 2 / n * π) / 2 = (k+1)/n*π by ring,
    show (2 * (k:ℝ) / n * π - 2 / n * π) / 2 = (k-1)/n*π by ring]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (h _ (by linarith) upper))
    (h _ (by linarith) (by linarith))

def normal (u z : ℂ) : ℝ := z.re + (1 - u.re) / u.im * z.im

theorem unit_re_lt {u : ℂ} (hu : ‖u‖ = 1) (hs : 0 < u.im) : u.re < 1 := by
  nlinarith [unit_sum hu]

theorem normal_le {u z : ℂ} (hu : ‖u‖ = 1) (hs : 0 < u.im)
    (hz : ‖z‖ = 1) (lt : z.re ≤ u.re) : normal u z ≤ 1 := by
  have le := lt.trans (unit_re_lt hu hs).le
  have p : 0 ≤ 1 - z.re := sub_nonneg.mpr le
  have q : 0 ≤ 1 - u.re := sub_nonneg.mpr (unit_re_lt hu hs).le
  have k : ((1 - z.re)*u.im)^2 - ((1-u.re)*z.im)^2 =
      2 * (1-u.re) * (1-z.re) * (u.re-z.re) := by
    linear_combination (1-z.re)^2 * unit_sum hu - (1-u.re)^2 * unit_sum hz
  have nn := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) q) p)
    (sub_nonneg.mpr lt)
  rw [normal,div_mul_eq_mul_div,add_comm,← le_sub_iff_add_le,div_le_iff₀ hs]
  nlinarith only [nn,k,mul_nonneg p hs.le]

theorem normal_root (h : 3 ≤ n) {k : ℕ} (hk : k < n) :
    normal (step n) (step n ^ k) ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · simp [normal]
  exact normal_le (rot_norm _) (step_pos h) (unit_power _ _) (cos_le pos hk)

def wall (c a : ℂ) (i : Fin n) (p : Plane) := normal (step n) (frame c a i p)

theorem continuous_wall (c a : ℂ) (i : Fin n) : Continuous (wall c a i) := by
  unfold wall normal
  exact (Complex.continuous_re.comp (continuous_frame c a i)).add
    (continuous_const.mul (Complex.continuous_im.comp (continuous_frame c a i)))

theorem wall_affine (c a : ℂ) (i : Fin n) (p q : Plane)
    {r s : ℝ} (sum : r + s = 1) :
    wall c a i (r • p + s • q) = r * wall c a i p + s * wall c a i q := by
  unfold wall normal
  rw [frame_affine c a i p q sum]
  simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem wall_first (ha : a ≠ 0) (c : ℂ) (i : Fin n) :
    wall c a i (vertex c a n i) = 1 := by simp [wall,normal,frame_vertex ha]

theorem normal_self {u : ℂ} (hu : 0 < u.im) : normal u u = 1 := by
  rw [normal,div_mul_cancel₀ _ hu.ne',add_sub_cancel]

theorem wall_second (ha : a ≠ 0) (h : 3 ≤ n) (c : ℂ) (i : Fin n) :
    wall c a i (vertex c a n (ProblemStatement.next i)) = 1 := by
  rw [wall,frame_next_vertex ha]
  exact normal_self (step_pos h)

/-- At one vertex all the other radial projections are at most the
cosine of the first step. -/
theorem projected_vertex (ha : a ≠ 0) (c : ℂ) {i j : Fin n} (ne : i ≠ j) :
    (frame c a i (vertex c a n j)).re ≤ (step n).re := by
  obtain ⟨k,lt,e⟩ := frame_root ha c i j
  rw [e]
  refine cos_le ?_ lt
  by_contra! h
  rw [show k = 0 by omega,pow_zero] at e
  apply ne
  apply vertex_injective ha c
  apply coord_injective
  rw [frame_coord ha c i (vertex _ _ _ j),e,mul_one,vertex,coord_pt]

/-- For any two distinct radii of a regular polygon, the sum of
normalized projections of a point in its convex hull is at most
one plus the cosine of one step. The radii need not be adjacent. -/
theorem pair_support (ha : a ≠ 0) {i j : Fin n} (ne : i ≠ j)
    {p} (hp : p ∈ polygon c a n) :
    (frame c a i p).re + (frame c a j p).re ≤ 1 + (step n).re := by
  let S := {p | (frame c a i p).re + (frame c a j p).re ≤ 1 + (step n).re}
  have cv : Convex ℝ S := by
    intro x hx y hy r s hr hs e
    simp only [S,Set.mem_setOf_eq,frame_affine c a i x y e,frame_affine c a j x y e,
      Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] at *
    linarith only [mul_le_mul_of_nonneg_left hx hr,mul_le_mul_of_nonneg_left hy hs,
      congrArg (fun t => t * (1 + (step n).re)) e]
  apply convexHull_min ?_ cv hp
  rintro _ ⟨k,rfl⟩
  simp only [S,Set.mem_setOf_eq]
  rcases eq_or_ne i k with rfl|u
  · rw [frame_vertex ha,Complex.one_re]
    exact add_le_add le_rfl (projected_vertex ha c ne.symm)
  exact (add_le_add (projected_vertex ha c u)
    ((Complex.re_le_norm _).trans (frame_unit ha c j k).le)).trans_eq (add_comm ..)

theorem sum_frame_next (h : 3 ≤ n) (c a : ℂ) (i : Fin n) (p : Plane) :
    (frame c a i p).re + (frame c a (ProblemStatement.next i) p).re =
    (1 + (step n).re) * wall c a i p := by
  rw [wall,normal,frame_next,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  field_simp [(step_pos h).ne']
  linear_combination (frame c a i p).im * unit_sum (show ‖step n‖ = 1 from rot_norm _)

theorem wall_le (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) {p}
    (hp : p ∈ polygon c a n) : wall c a i p ≤ 1 := by
  have ne : i ≠ ProblemStatement.next i := by
    intro e
    have x := frame_next_vertex ha c i
    rw [← e,frame_vertex ha] at x
    exact (step_primitive (by omega : 0 < n)).ne_one (by omega) x.symm
  have s := pair_support ha ne hp
  rw [sum_frame_next h] at s
  have u : ‖step n‖ = 1 := rot_norm _
  have k := step_pos h
  have v : 0 < 1 + (step n).re := by nlinarith [unit_sum u]
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using s) v

/-- No base radius index, size or nondegeneracy hypotheses are needed. -/
theorem radial_distance {p} (hp : p ∈ polygon c a n) :
    ‖coord p - c‖ ≤ ‖a‖ := by
  let l : Plane →ₗ[ℝ] ℂ := ⟨⟨coord,coord_add⟩,fun r x => coord_smul r x⟩
  rw [← dist_eq_norm,← Metric.mem_closedBall]
  apply convexHull_min _ ((convex_closedBall c ‖a‖).linear_preimage l) hp
  rintro _ ⟨i,rfl⟩
  change coord (vertex c a n i) ∈ Metric.closedBall _ _
  rw [Metric.mem_closedBall,dist_eq_norm,vertex,coord_pt,add_sub_cancel_left,radial_norm]

theorem norm_le (ha : a ≠ 0) (i : Fin n) {p} (hp : p ∈ polygon c a n) :
    ‖frame c a i p‖ ≤ 1 := by
  rw [frame,norm_div,radial_norm]
  exact (div_le_one (norm_pos_iff.mpr ha)).mpr (radial_distance hp)

/-- A point on the circumcircle which belongs to the filled hull
must be one of the generating vertices. This is just extremality
in the strictly convex closed unit disk. -/
theorem on_unit_circle (ha : a ≠ 0) (i : Fin n) {p} (hp : p ∈ polygon c a n)
    (unit : ‖frame c a i p‖ = 1) : p ∈ Set.range (vertex c a n) := by
  refine extremePoints_convexHull_subset (show p ∈ Set.extremePoints ℝ (polygon c a n) from ⟨hp,?_⟩)
  intro x hx y hy xy
  have disk {q : Plane} (h : q ∈ polygon c a n) :
      frame c a i q ∈ Metric.closedBall (0:ℂ) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact norm_le ha i h
  by_cases e : frame c a i x = frame c a i y
  · have r : x = y := by
      apply coord_injective
      rw [frame_coord ha c i x,frame_coord ha c i y,e]
    rw [r,openSegment_same,Set.mem_singleton_iff] at xy
    exact r.trans xy.symm
  obtain ⟨r,s,hr,hs,t,rfl⟩ := xy
  have inn := strictConvex_closedBall ℝ (0:ℂ) 1 (disk hx) (disk hy) e hr hs t
  rw [interior_closedBall _ one_ne_zero,Metric.mem_ball,dist_zero_right,← frame_affine c a i x y t] at inn
  exact False.elim (inn.ne unit)

end
end PolygonDissection.Research.RowGraph.RegularHull
end

section
-- Source: PolygonDissection/Research/RowGraph/Straight.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Banks
-- import hoisted: import PolygonDissection.Research.EndpointGeometry.Germs

/-! # Straight circuits on the actual subdivision

Retain the exterior for now. A step of a straight circuit goes from
an incoming true edge to the preceding non-flat sector in the rotation.
This is exactly the existing full local involution on endpoint flags.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry
open scoped Classical
noncomputable section

variable {K : Type*} [Fintype K] {Q : Option K → Set Plane} (w : Raw Q) (h : RayUnique w)
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

/-- The cyclic reading order, before cutting at the exterior. -/
def follow : Equiv.Perm X := (truePerm D).trans (sectorPerm w h).symm

local notation "σ" => follow w h

theorem follow_flag (x : X) : fullJoin w h (x,true) = (σ x,false) := rfl

theorem prior_flag (x : X) : fullJoin w h (x,false) = ((σ).symm x,true) := rfl

theorem follow_point (x : X) : w.edges.p (σ x) = w.edges.q x :=
  fullJoin_foot w h (x,true)

theorem follow_owner (x : X) : w.edges.owner (σ x) ≠ w.edges.owner x :=
  fullJoin_owner_ne w h (x,true)

theorem follow_corner (x : X) : sectorPerm w h (σ x) = truePerm D x :=
  (sectorPerm w h).apply_symm_apply _

theorem follow_exact {x y : X} (rev : reverseEnds w x y) :
    σ x = y ∧ σ y = x :=
  ⟨congrArg Prod.fst (fullJoin_exact w h rev true),
   congrArg Prod.fst (fullJoin_exact w h (x := y) (y := x) ⟨rev.2.symm,rev.1.symm⟩ true)⟩

theorem exact_iff_return (x : X) : reverseEnds w x (σ x) ↔ σ (σ x) = x := by
  refine ⟨fun e => (follow_exact w h e).2,fun e => ⟨?_,(follow_point w h x).symm⟩⟩
  rw [← follow_point w h,e]

def chord (x : X) := vector (w.edges.p x) (w.edges.q x)

theorem vector_ne_zero {a b : Plane} (ne : a ≠ b) : vector a b ≠ 0 := by
  intro eq
  exact ne (Prod.ext (sub_eq_zero.mp (show b.1-a.1 = 0 from congrArg Complex.re eq)).symm
    (sub_eq_zero.mp (show b.2-a.2 = 0 from congrArg Complex.im eq)).symm)

theorem chord_ne (x : X) : chord w x ≠ 0 := vector_ne_zero (w.edges.edge x).1

theorem vector_reverse (a b : Plane) : vector b a = -vector a b := by
  apply Complex.ext <;> simp [vector]

theorem same_direction {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (eq : a.arg = b.arg) :
    ∃ r : ℝ, 0 < r ∧ b = (r : ℂ) * a := by
  refine ⟨‖b‖/‖a‖, div_pos (norm_pos_iff.mpr hb) (norm_pos_iff.mpr ha),?_⟩
  rw [Complex.ofReal_div]
  exact ((Complex.arg_eq_arg_iff ha hb).mp eq).symm

open LeafTrueRuns CellKernelIntervals GeometricSubdivision LocalPolygonGeometry
open CellIncidence CellEdgeGraph LeafRigidCorners CellFaceOrder

include h in
/-- A true corner starting somewhere on a subdivided run, pointing
along that run, must be the run's own start or lie at its far end.
An arbitrary raw vertex in the interior need not be a corner of
the run's owner. -/
theorem departure_on_run {i : Option K} {a l : O} {m : ℕ} (y : X)
    (run : Run D (trueCorner (Q i)) a l m) (own : a.1 = i)
    (atY : w.edges.p y ∈ edgeSet (w.data.start a) (w.data.finish l))
    (dir : (ray D a).arg = (ray D y.val).arg) :
    a = y.val ∨ w.edges.p y = w.data.finish l := by
  have cell (z : O) (e : (ray D z).arg = (ray D y.val).arg)
      (p : w.edges.p y ∈ edgeSet (w.data.start z) (w.data.finish z)) :
      z = y.val ∨ w.edges.p y = w.data.finish z := by
    have v : w.edges.p y ∈ w.vertices := by
      rw [← Finset.mem_coe,← w.start_range]
      exact ⟨y.val,rfl⟩
    have t : w.edges.p y ∈ occurrenceSet w.v w.s z ∩ (w.vertices : Set Plane) :=
      ⟨(occurrence_support D z).symm ▸ p,v⟩
    rw [cell_endpoints D w.vertices w.exactParams z] at t
    exact Or.imp_left (fun q => same_ray w h q.symm e) t
  induction run with
  | single z => exact cell z dir atY
  | @step z l m mid tail ih =>
    obtain ⟨c,hc,hx,hy,_,_⟩ := LeafTrueRunSegments.trueRun_chord D w.vertices w.size w.distinct
      w.boundary w.intersections w.exactParams w.vertex_mem i tail own
    obtain ⟨r,hr,s,t⟩ := LeafStraightRuns.raw_flat_forward D w.vertices w.size w.distinct
      w.boundary w.intersections w.exactParams w.vertex_mem z (own.symm ▸ mid)
    have rayEq : ray D (w.data.phi z) = (r : ℂ) * ray D z := by
      apply Complex.ext <;> simp only [ray,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,add_zero,w.data.phi_endpoint] <;> assumption
    have dir' : (ray D (w.data.phi z)).arg = (ray D y.val).arg := by
      rw [rayEq,Complex.arg_real_mul _ hr,dir]
    have ne : w.data.phi z ≠ y.val := by
      intro e
      apply mid
      rw [← w.data.phi_endpoint]
      have v := y.property
      rw [← e] at v
      rw [← own]
      exact v
    rw [w.data.phi_endpoint] at hx hy
    have split := LeafTrueRunSegments.positive_join_cover (w.data.start z) (w.data.finish z)
      (w.data.finish l) (c*r) (mul_pos hc hr) (by rw [hx,s,mul_assoc]) (by rw [hy,t,mul_assoc])
    rcases split atY with left|right
    · rcases cell _ dir left with e|e
      · exact .inl e
      exact (ne (same_ray w h ((w.data.phi_endpoint z).trans e.symm) dir')).elim
    rw [← w.data.phi_endpoint] at right
    exact .inr ((ih own right dir').resolve_left ne)

include h in
/-- The half-open true edges of any one directed line are disjoint. -/
theorem departure {x y : X} (dir : (chord w x).arg = (chord w y).arg)
    (atY : w.edges.p y ∈ edgeSet (w.edges.p x) (w.edges.q x))
    (ne : w.edges.p y ≠ w.edges.q x) : x = y := by
  have last : w.edges.q x = w.data.finish (trueLast D x) := nextTrue_point D x
  rw [last] at atY ne
  rw [chord,chord,first_ray,first_ray] at dir
  exact Subtype.ext ((departure_on_run w h y (trueRun_spec D x).1 rfl atY dir).resolve_right ne)

/-- At an uncut join the intermediate sector is either genuine
(a change of bank) or flat (a mark on the same bank). -/
def Fold (x : X) := IsCorner w (w.data.rho (σ x).val)

theorem germ_follow (x : X) :
    germ w (x,true) = if Fold w h x then (σ x).val else w.data.rho (σ x).val := by
  change w.data.rho.symm (truePerm D x).val = _
  rw [← follow_corner w h]
  change w.data.rho.symm (nextSector w h (σ x)).val = _
  unfold Fold nextSector
  split <;> simp_all

theorem fold_iff_germ (x : X) : Fold w h x ↔ germ w (x,true) = (σ x).val := by
  rw [germ_follow]
  split
  · simp [*]
  · exact iff_of_false ‹_› (w.data.rho_ne _)

theorem incoming_arg (x : X) : (-chord w x).arg = (ray D (germ w (x,true))).arg := by
  rw [chord,← vector_reverse]
  exact germ_ray w (x,true)

theorem fold_ratio (x : X) (turn : Fold w h x) :
    ∃ c : ℝ, c < 0 ∧ chord w (σ x) = (c : ℂ) * chord w x := by
  have arg := incoming_arg w x
  rw [(fold_iff_germ w h x).mp turn,← first_ray] at arg
  obtain ⟨k,hk,eq⟩ := same_direction (neg_ne_zero.mpr (chord_ne w x)) (chord_ne w _) arg
  exact ⟨-k,neg_neg_of_pos hk,by rw [eq,Complex.ofReal_neg,mul_neg,neg_mul]⟩

theorem straight_ratio (x : X) (mark : ¬Fold w h x) :
    ∃ c : ℝ, 0 < c ∧ chord w (σ x) = (c : ℂ) * chord w x := by
  have arg := incoming_arg w x
  rw [germ_follow w h,if_neg mark] at arg
  obtain ⟨k,hk,eq⟩ := (flat_ray w _).mp mark
  rw [Equiv.symm_apply_apply] at eq
  obtain ⟨r,hr,er⟩ := same_direction (neg_ne_zero.mpr (chord_ne w x)) (ray_ne D _) arg
  have f : (chord w (σ x)).arg = (ray D (σ x).val).arg := first_ray w _
  rw [eq,er,mul_neg (r:ℂ),neg_neg,Complex.arg_real_mul _ hk,Complex.arg_real_mul _ hr] at f
  exact same_direction (chord_ne w x) (chord_ne w _) f.symm

theorem follow_ratio (x : X) :
    ∃ c : ℝ, c ≠ 0 ∧ chord w (σ x) = (c : ℂ) * chord w x ∧ (c < 0 ↔ Fold w h x) := by
  by_cases turn : Fold w h x
  · obtain ⟨c,hc,e⟩ := fold_ratio w h x turn
    exact ⟨c,hc.ne,e,iff_of_true hc turn⟩
  · obtain ⟨c,hc,e⟩ := straight_ratio w h x turn
    exact ⟨c,hc.ne',e,iff_of_false (not_lt.mpr hc.le) turn⟩

theorem exact_fold {x y : X} (rev : reverseEnds w x y) : Fold w h x := by
  by_contra mark
  obtain ⟨c,hc,eq⟩ := straight_ratio w h x mark
  have back : chord w (σ x) = -chord w x := by
    rw [(follow_exact w h rev).1,chord,chord,←rev.2,←rev.1,vector_reverse]
  rw [back] at eq
  have zero : ((c:ℂ) + 1) * chord w x = 0 := by rw [add_mul,one_mul,← eq,neg_add_cancel]
  have bad : c + 1 = 0 := by exact_mod_cast (mul_eq_zero.mp zero).resolve_right (chord_ne w x)
  linarith

theorem fold_of_all_true (x : X) (sharp : AllTrueAt w (w.edges.q x)) :
    Fold w h x :=
  sharp _ ((w.data.rho_start _).trans (follow_point w h x))


end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/LeafDirectionalBoundary.lean
-- import hoisted: import PolygonDissection.LeafProjectedRigidFaces

/-! A signed edge valuation can be nonlinear across directions. Real
homogeneity on each line suffices to ignore all straight subdivisions. -/
namespace PolygonDissection.LeafDirectionalBoundary
open Set ProblemStatement LeafRawPlacement LeafRigidCorners LeafProjectedArea
open CellOwnerWitness LeafCornerOccurrences LeafTrueRuns LeafTruePermutation CellProjectedAreaReadout
open LeafActualCongruence LeafRigidOrientation CommonEdgeOwners
open scoped BigOperators Classical
noncomputable section

structure Valuation where
  val : Plane → ℝ
  scale : ∀ (k : ℝ) (v : Plane), val (k • v) = k * val v

def chord (F : Valuation) (p q : Plane) := F.val (q - p)

theorem reverse (F : Valuation) (p q : Plane) : chord F q p = -chord F p q := by
  have h := F.scale (-1) (q-p)
  simpa [chord] using h

theorem prune_chord (F : Valuation) (p q r : Plane) (k : ℝ)
    (hx : r.1-p.1 = k*(q.1-p.1)) (hy : r.2-p.2 = k*(q.2-p.2)) :
    chord F p q = chord F p r - chord F q r := by
  have h : r-p = k • (q-p) := Prod.ext hx hy
  have h' : r-q = (k-1) • (q-p) := by
    apply Prod.ext <;> change _-_ = (k-1)*(_-_)
    · linarith only [hx]
    · linarith only [hy]
  simp only [chord,h,h',F.scale]; ring

variable {A : Type*} [Fintype A] {Q U : Option A → Set Plane}
variable (w : Raw Q)
def face (F : Valuation) (i : Option A) : ℝ :=
  ∑ d : FaceStops w i, chord F (w.edges.p d.val) (w.edges.q d.val)

def edgeFace (V : Plane → Plane → ℝ) (i : Option A) : ℝ :=
  ∑ d : FaceStops w i, V (w.edges.p d.val) (w.edges.q d.val)

theorem balance_rule (V : Plane → Plane → ℝ) (rev : ∀ p q, V q p = -V p q)
    (flat : ∀ p q r : Plane, ∀ k : ℝ, r.1-p.1=k*(q.1-p.1) → r.2-p.2=k*(q.2-p.2) →
      V p q = V p r - V q r) :
    edgeFace w V none + ∑ i, edgeFace w V (some i) = 0 := by
  classical
  let D := w.data
  let R := fun i p => trueCorner (Q i) p
  let raw (a : Occurrence w.n w.s) := V (D.start a) (D.finish a)
  let coarse (a : Occurrence w.n w.s) := V (D.start a) (firstFinish D R (true_owner_hits w) a)
  let stop (a : Occurrence w.n w.s) := decide (R a.1 (D.start a))
  have sum0 : (∑ a, raw a) = 0 := by
    let e : Equiv.Perm (Occurrence w.n w.s) := ⟨D.twin,D.twin,D.twin_involutive,D.twin_involutive⟩
    have anti (a) : raw (e a) = - raw a := by
      change V (D.start (D.twin a)) (D.finish (D.twin a)) = _
      have hp : D.start (D.twin a) = D.finish a := (D.twin_reverse a).1
      have hq : D.finish (D.twin a) = D.start a := (D.twin_reverse a).2
      rw [hp,hq]; exact rev _ _
    have he := Equiv.sum_comp e raw
    simp_rw [anti] at he
    rw [Finset.sum_neg_distrib] at he; linarith
  have hpr := AreaSuccessorPrune.sum_prune D.phi stop raw coarse (by
    intro a
    cases h : stop (D.phi a)
    · have hs := of_decide_eq_false h
      have he := finish_of_skip D R (true_owner_hits w) a hs
      obtain ⟨k,hr,_⟩ := first_spec D R (true_owner_hits w) a
      obtain ⟨c,_,hc,hd,_⟩ := LeafTrueRunSegments.trueRun_chord D w.vertices w.size w.distinct
        w.boundary w.intersections w.exactParams w.vertex_mem a.1 hr rfl
      simp only [Bool.false_eq_true,if_false,coarse,raw,D.phi_endpoint,← he]
      exact flat _ _ _ c hc hd
    · change decide (R (D.phi a).1 (D.start (D.phi a))) = true at h
      have he := finish_of_stop D R (true_owner_hits w) a (of_decide_eq_true h)
      simp only [if_true,sub_zero,coarse,raw,he,D.phi_endpoint])
  let value (d : Corner D) := V (w.edges.p d) (w.edges.q d)
  have value_eq (d : Corner D) : value d = coarse d.val := by
    unfold coarse value
    rw [finish_at_true_corner D R (true_owner_hits w) d rfl]
    rfl
  rw [← Fintype.sum_option]
  change (∑ i, ∑ d : FaceStops w i, value d.val) = 0
  rw [Fintype.sum_fiberwise (fun d : Corner D => d.val.1) value]
  simp_rw [value_eq]
  let stops := Finset.univ.filter (fun a : Occurrence w.n w.s => R a.1 (D.start a))
  rw [← Finset.sum_subtype stops (fun a => by simp [stops,R]) coarse,Finset.sum_filter]
  simpa only [sum0,stop,decide_eq_true_eq] using hpr.symm

theorem balance (F : Valuation) : face w F none + ∑ i, face w F (some i) = 0 :=
  balance_rule w (chord F) (reverse F) (prune_chord F)

/-- Only the actual motion of each owner matters. Reversing boundary order
is accounted for before applying the valuation. -/
def transports (F G : Valuation) (f : RigidMotion) : Prop := ∀ p q,
  (if orientation f = 1 then chord G (f.toEquiv p) (f.toEquiv q)
   else chord G (f.toEquiv q) (f.toEquiv p)) = chord F p q

def transportsOn (F G : Valuation) (f : RigidMotion) (i : Option A) : Prop :=
  ∀ x : FaceStops w i, let p := w.edges.p x.val; let q := w.edges.q x.val
    (if orientation f = 1 then chord G (f.toEquiv p) (f.toEquiv q)
     else chord G (f.toEquiv q) (f.toEquiv p)) = chord F p q

theorem transport_rule (s : Raw U) (V W : Plane → Plane → ℝ) (f : RigidMotion) (i j : Option A)
    (cw : ∀ k, IsClosed (Q k)) (rw' : ∀ k, closure (interior (Q k)) = Q k)
    (cs : ∀ k, IsClosed (U k)) (rs : ∀ k, closure (interior (U k)) = U k)
    (hf : f.toEquiv '' Q i = U j) (move : ∀ x : FaceStops w i,
      (if orientation f = 1 then W (f.toEquiv (w.edges.p x.val)) (f.toEquiv (w.edges.q x.val))
       else W (f.toEquiv (w.edges.q x.val)) (f.toEquiv (w.edges.p x.val))) =
          V (w.edges.p x.val) (w.edges.q x.val)) :
    edgeFace s W j = edgeFace w V i := by
  let E := onOwner w i
  let T := onOwner s j
  let e := congrEquiv E T (fun _ => f) (fun _ => hf)
  unfold edgeFace
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro x _
  have hy := (matchFun_spec E T (fun _ => f) (fun _ => hf) x).2
  have own : f.toEquiv '' Q x.val.val.1 = U (e x).val.val.1 := by rw [x.property,(e x).property,hf]
  have ends := LeafTrueEdgeSide.oriented_ends w cw rw' s x.val (e x).val f cs rs own hy
  have h := move x
  by_cases ho : orientation f = 1
  · rw [if_pos ho] at ends h
    exact (congrArg (fun z : Plane × Plane => W z.1 z.2) ends).trans h
  · rw [if_neg ho] at ends h
    exact (congrArg (fun z : Plane × Plane => W z.1 z.2) ends).trans h

theorem transport_on (s : Raw U) (F G : Valuation) (f : RigidMotion) (i j : Option A)
    (cw : ∀ k, IsClosed (Q k)) (rw' : ∀ k, closure (interior (Q k)) = Q k)
    (cs : ∀ k, IsClosed (U k)) (rs : ∀ k, closure (interior (U k)) = U k)
    (hf : f.toEquiv '' Q i = U j) (move : transportsOn w F G f i) :
    face s G j = face w F i :=
  transport_rule w s (chord F) (chord G) f i j cw rw' cs rs hf move

theorem transport (s : Raw U) (F G : Valuation) (f : RigidMotion) (i j : Option A)
    (cw : ∀ k, IsClosed (Q k)) (rw' : ∀ k, closure (interior (Q k)) = Q k)
    (cs : ∀ k, IsClosed (U k)) (rs : ∀ k, closure (interior (U k)) = U k)
    (hf : f.toEquiv '' Q i = U j) (move : transports F G f) :
    face s G j = face w F i :=
  transport_on w s F G f i j cw rw' cs rs hf (fun x => move _ _)

end
end PolygonDissection.LeafDirectionalBoundary
#print axioms PolygonDissection.LeafDirectionalBoundary.balance
#print axioms PolygonDissection.LeafDirectionalBoundary.transport
end

section
-- Source: PolygonDissection/Research/Filling/Circuit.lean
-- import hoisted: import PolygonDissection.Research.Filling.Trace
-- import hoisted: import PolygonDissection.InteriorScopeCircuit
-- import hoisted: import PolygonDissection.Research.RowGraph.Sight

/-! # A boundary graph with two domains is a simple circuit -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope RowGraph.Secant
open scoped Classical
noncomputable section

/-- It suffices that one nondegenerate edge be disjoint from
the others in its relative interior. -/
theorem separates {n : ℕ} (p : Fin n → Plane) (i : Fin n)
    (ne : p i ≠ p (next i))
    (alone : ∀ j, j ≠ i → ∀ x ∈ edge p i ∩ edge p j, x = p i ∨ x = p (next i)) :
    ¬ IsPreconnected (⋃ j, edge p j)ᶜ := by
  let e := Complex.equivRealProdCLM.symm
  let f := e.toLinearEquiv.toLinearMap.toAffineMap
  have inj : Function.Injective f := e.injective
  let q := f ∘ p
  have eq (j : Fin n) : f '' edge p j = segment ℝ (q j) (q (finRotate n j)) := by
    rw [SimplePolygonLocal.rotate_eq_next]
    exact image_segment ℝ f _ _
  intro conn
  have sep : IsPreconnected (RowGraph.Secant.trace (finRotate n) q)ᶜ := by
    have ck := conn.image f (show Continuous f from e.continuous).continuousOn
    rw [show f '' (⋃ j, edge p j)ᶜ = (f '' (⋃ j, edge p j))ᶜ from
      e.toEquiv.image_compl _,image_iUnion] at ck
    simp_rw [eq] at ck
    exact ck
  obtain ⟨z,m⟩ : (openSegment ℝ (p i) (p (next i))).Nonempty :=
    ⟨_,1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have g : f z ∈ openSegment ℝ (q i) (q (finRotate n i)) := by
    rw [SimplePolygonLocal.rotate_eq_next]
    unfold q
    rw [Function.comp_apply,Function.comp_apply,← image_openSegment]
    exact mem_image_of_mem f m
  refine exposed _ _ i (by rw [SimplePolygonLocal.rotate_eq_next]; exact inj.ne ne) g ?_ sep
  intro j h t
  rw [← eq,inj.mem_set_image] at t
  rcases alone j h z ⟨openSegment_subset_segment ℝ _ _ m,t⟩ with rfl|rfl
  · exact ne (left_mem_openSegment_iff.mp m)
  exact ne (right_mem_openSegment_iff.mp m)

/-- With one interior and one exterior domain, *any* circuit in
the embedded boundary graph gives the whole frontier. Boundedness
is not required. -/
theorem circuit_boundary {A : Set Plane} (reg : core A = A)
    (inside : IsConnected (interior A)) (outside : IsConnected Aᶜ)
    (D : SegmentGraph (frontier A)) : SimpleBoundary A := by
  have closed : IsClosed A := reg ▸ (show IsClosed (core A) from isClosed_closure)
  have fr : (frontier A).Nonempty := nonempty_frontier_iff.mpr
    ⟨inside.nonempty.mono interior_subset,nonempty_compl.mp outside.nonempty⟩
  obtain ⟨x,m⟩ := fr
  have start : Nonempty ↥D.verts := by
    rcases D.support.subset m with p|p
    · exact ⟨⟨x,p⟩⟩
    obtain ⟨p,_⟩ := mem_iUnion.mp p
    exact ⟨p⟩
  obtain ⟨n,h,w,inj,adj⟩ := finite_circuit D.graph start.some (other_neighbor reg D)
  let p (i : Fin n) := (w i).val
  have sub : (⋃ i, edge p i) ⊆ frontier A := iUnion_subset fun i y v =>
    D.support.symm.subset (Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr
      ⟨_,mem_iUnion.mpr ⟨adj i,v⟩⟩⟩))
  have meet (i j) (ne : i ≠ j) (z) (m : z ∈ edge p i ∩ edge p j) :
      (z = p i ∨ z = p (next i)) ∧ (z = p j ∨ z = p (next j)) := by
    rcases D.embedded (adj i) (adj j) z m with e|e|e
    · exact (ne (inj e.1)).elim
    · exact (SimplePolygonLocal.next_next_ne_self h i
        ((congrArg next (inj e.2)).trans (inj e.1).symm)).elim
    exact e
  let i : Fin n := ⟨0,by omega⟩
  have sep := separates p i (fun e => (adj i).ne (Subtype.ext e))
    (fun j t y m => (meet i j t.symm y m).1)
  exact ⟨n,h,p,Subtype.val_injective.comp inj,
    (minimal_separator closed reg inside.2 outside.2 sub sep).symm,meet⟩

end
end PolygonDissection.Research.Filling
end

section
-- Source: PolygonDissection/Research/Filling/Components.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.Filling.Chambers
-- import hoisted: import PolygonDissection.Research.Filling.Domains

/-! # Interior components of sets with a finite segment cover -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

/-- The component as a subset of the original plane. -/
def region (c : ConnectedComponents U) : Set Plane :=
  Subtype.val '' ((ConnectedComponents.mk : U → ConnectedComponents U) ⁻¹' {c})

theorem region_mk (z : U) :
    region (ConnectedComponents.mk z) = connectedComponentIn U z.val := by
  rw [region,connectedComponents_preimage_singleton,connectedComponentIn_eq_image z.property]

theorem region_sub (c : ConnectedComponents U) : region c ⊆ U := by
  rintro _ ⟨z,_,rfl⟩
  exact z.property

theorem region_open (op : IsOpen U) (c : ConnectedComponents U) : IsOpen (region c) := by
  obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
  rw [region_mk]
  exact op.connectedComponentIn

theorem region_frontier (op : IsOpen U) (c : ConnectedComponents U) :
    frontier (region c) ⊆ frontier U := by
  obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
  rw [region_mk]
  exact boundary_component op _

theorem region_conn (c : ConnectedComponents U) : IsConnected (region c) := by
  obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
  rw [region_mk]
  exact isConnected_connectedComponentIn_iff.mpr z.property

theorem component_disjoint {c d : ConnectedComponents U} (ne : c ≠ d) :
    Disjoint (region c) (region d) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,(h : ConnectedComponents.mk z = c),rfl⟩
    ⟨y,(k : ConnectedComponents.mk y = d),e⟩
  exact ne (h.symm.trans ((congrArg ConnectedComponents.mk (Subtype.ext e.symm)).trans k))

theorem region_cover (m : x ∈ U) : ∃ c : ConnectedComponents U, x ∈ region c :=
  ⟨ConnectedComponents.mk ⟨x,m⟩,⟨x,m⟩,rfl,rfl⟩

theorem iUnion_region : (⋃ c : ConnectedComponents U, region c) = U :=
  Subset.antisymm (iUnion_subset region_sub) fun _ h => mem_iUnion.mpr (region_cover h)

/-- Each open component contains an entire nonempty member of
any relatively dense family of preconnected subsets. -/
theorem components_embed {ι : Type*} (op : IsOpen U) (S : ι → Set Plane)
    (inside : ∀ i, IsPreconnected (S i) ∧ S i ⊆ U) (dense : U ⊆ closure (⋃ i, S i)) :
    ∃ f : ConnectedComponents U → ι, Function.Injective f ∧
      ∀ c, (S (f c)).Nonempty ∧ S (f c) ⊆ region c := by
  have each (c : ConnectedComponents U) : ∃ i, (S i).Nonempty ∧ S i ⊆ region c := by
    obtain ⟨x,hx⟩ := (region_conn c).nonempty
    obtain ⟨y,r,u⟩ := mem_closure_iff.mp (dense (region_sub c hx)) _ (region_open op c) hx
    obtain ⟨i,h⟩ := mem_iUnion.mp u
    refine ⟨i,⟨y,h⟩,?_⟩
    obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe c
    rw [region_mk] at r ⊢
    rw [connectedComponentIn_eq r]
    exact (inside i).1.subset_connectedComponentIn h (inside i).2
  choose f hf using each
  refine ⟨f,?_,hf⟩
  intro i j e
  obtain ⟨x,hx⟩ := (hf i).1
  exact Classical.byContradiction fun h =>
    Set.disjoint_left.mp (component_disjoint h) ((hf i).2 hx) ((hf j).2 (e ▸ hx))

/-- The line arrangement supplies a finite such family. -/
theorem components_finite (op : IsOpen U) (b : SegmentCover (frontier U)) :
    Finite (ConnectedComponents U) := by
  obtain ⟨C,fin,cv,cov⟩ := chambers op b
  letI := fin.fintype
  rw [← closure_iUnion_of_finite] at cov
  obtain ⟨f,h,_⟩ := components_embed op (fun z : C => z.val)
    (fun z => ⟨(cv _ z.property).1.isPreconnected,(cv _ z.property).2⟩)
    (subset_closure.trans cov.subset)
  exact Finite.of_injective f h

/-- In particular the number of components cannot increase on
passing from a subspace to an open region in which it is dense. -/
theorem components_anti [Finite (ConnectedComponents U)] (op : IsOpen V)
    (sub : U ⊆ V) (dense : V ⊆ closure U) :
    Nat.card (ConnectedComponents V) ≤ Nat.card (ConnectedComponents U) := by
  obtain ⟨f,h,_⟩ := components_embed op (region (U := U))
    (fun u => ⟨(region_conn u).2,(region_sub u).trans sub⟩)
    (by rw [iUnion_region];exact dense)
  exact Nat.card_le_card_of_injective f h

theorem closure_piece (op : IsOpen U) (conn : IsConnected U)
    (b : SegmentCover (frontier U)) (c : IsCompact H) (sub : U ⊆ H) :
    InteriorConnectedPolygon (closure U) := by
  have inc : U ⊆ interior (closure U) := interior_maximal subset_closure op
  exact ⟨⟨c.of_isClosed_subset isClosed_closure (closure_minimal sub c.isClosed),
    conn.closure,conn.nonempty.mono inc,b.polygonal_closure op⟩,
    conn.subset_closure inc interior_subset⟩

theorem close_disjoint (v : IsOpen V) (d : Disjoint U V) :
    Disjoint (interior (closure U)) (interior (closure V)) :=
  (((d.closure_left v).mono_left interior_subset).closure_right isOpen_interior).mono_right
    interior_subset

variable {ι : Type*} {P : ι → Set Plane}

/-- The actual index type of the decomposition into connected
interiors. Empty interiors contribute no indices. -/
abbrev Atoms (P : ι → Set Plane) := (i : ι) × ConnectedComponents (interior (P i))

theorem atoms_finite [Finite ι] (b : ∀ i, SegmentCover (frontier (P i))) :
    Finite (Atoms P) := by
  letI : ∀ i : ι, Finite (ConnectedComponents (interior (P i))) := fun i =>
    components_finite (isOpen_interior (s := P i)) ((b i).mono frontier_interior_subset)
  exact inferInstanceAs (Finite ((i : ι) × ConnectedComponents (interior (P i))))

theorem atom_disjoint (d : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    {i j : Atoms P} (ne : i ≠ j) : Disjoint (region i.2) (region j.2) := by
  obtain ⟨a,c⟩ := i
  obtain ⟨b,t⟩ := j
  by_cases m : a = b
  · subst b
    exact component_disjoint (show c ≠ t from fun e => ne (by rw [e]))
  exact (d m).mono (region_sub c) (region_sub t)

end
end PolygonDissection.Research.Filling
end

section
-- Source: PolygonDissection/Research/Filling/Envelope.lean
-- import hoisted: import PolygonDissection.Research.Filling.Chambers
-- import hoisted: import PolygonDissection.Research.Filling.Domains

/-! # Filling the bounded complementary domains of a polygonal region -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

/-- Filling keeps the original set, has no bounded complementary
domains and exposes no new boundary points. -/
structure Envelope (A F : Set Plane) : Prop where
  compact : IsCompact F
  subset : A ⊆ F
  boundary : frontier F ⊆ A
  outside : IsConnected Fᶜ

theorem far_point (c : IsCompact H) : Hᶜ.Nonempty := by
  exact nonempty_compl.mpr c.ne_univ

/-- Take the complement of the component containing the exterior of H. -/
theorem exists_envelope (cl : IsClosed A) (c : IsCompact H) (ext : IsConnected Hᶜ)
    (sub : A ⊆ H) : ∃ F, Envelope A F ∧ F ⊆ H := by
  obtain ⟨x,hx⟩ := ext.nonempty
  let U := connectedComponentIn Aᶜ x
  have out : Hᶜ ⊆ U := ext.2.subset_connectedComponentIn hx (compl_subset_compl.mpr sub)
  have inH : Uᶜ ⊆ H := by simpa using compl_subset_compl.mpr out
  refine ⟨Uᶜ,⟨c.of_isClosed_subset cl.isOpen_compl.connectedComponentIn.isClosed_compl inH,?_,?_,?_⟩,inH⟩
  · exact fun _ a u => connectedComponentIn_subset Aᶜ x u a
  · rw [frontier_compl]
    apply (boundary_component cl.isOpen_compl _).trans
    rw [frontier_compl]
    exact cl.frontier_subset
  · rw [compl_compl]
    exact isConnected_connectedComponentIn_iff.mpr (fun h => hx (sub h))

namespace Envelope
variable (e : Envelope A F)
include e

theorem side (conn : IsPreconnected U) (avoid : Disjoint U A) :
    U ⊆ interior F ∨ U ⊆ Fᶜ :=
  RegularClosedFromSectors.side_dichotomy F U e.compact.isClosed conn
    (avoid.mono_right e.boundary)

theorem minimal (c : IsCompact H) (ext : IsConnected Hᶜ) (sub : A ⊆ H) : F ⊆ H := by
  rcases e.side ext.2 (disjoint_compl_left.mono_right sub) with inside | h
  · obtain ⟨x,hx⟩ := far_point (c.union e.compact)
    exact (hx (Or.inr (interior_subset (inside fun m => hx (.inl m))))).elim
  exact compl_subset_compl.mp h

theorem unique (d : Envelope A G) : F = G :=
  Subset.antisymm (e.minimal d.compact d.outside d.subset) (d.minimal e.compact e.outside e.subset)

theorem transport (f : Plane ≃ₜ Plane) : Envelope (f '' A) (f '' F) := by
  refine ⟨e.compact.image f.continuous,image_mono e.subset,?_,?_⟩
  · rw [← f.image_frontier]
    exact image_mono e.boundary
  rw [← f.image_compl]
  exact e.outside.image f f.continuous.continuousOn

theorem regular (reg : core A = A) : core F = F := by
  apply Subset.antisymm (core_subset e.compact.isClosed)
  intro z hz
  by_cases h : z ∈ interior F
  · exact subset_closure h
  exact closure_mono (interior_mono e.subset)
    (show z ∈ core A from reg.symm ▸ e.boundary ⟨subset_closure hz,h⟩)

theorem frontier_sub : frontier F ⊆ frontier A :=
  fun _ h => ⟨subset_closure (e.boundary h),fun k => h.2 (interior_mono e.subset k)⟩

/-- Filling creates no new supporting lines. -/
theorem polygonal (reg : core A = A) (b : SegmentCover (frontier A)) :
    PolygonalBoundary F :=
  (b.mono e.frontier_sub).polygonal (e.regular reg)

end Envelope

end
end PolygonDissection.Research.Filling
end

section
-- Source: PolygonDissection/Research/RowGraph/Axis.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.Motion
-- import hoisted: import PolygonDissection.Research.RowGraph.Straight

/-! # A Euclidean coordinate on each actual straight circuit

The coordinate increases against the orientation of a chosen true
edge. We will choose the exterior edge on every exterior circuit.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

/-- Oriented arclength axis. -/
structure Axis where
  origin : Plane
  dir : ℂ
  unit : ‖dir‖ = 1

namespace Axis
variable (L : Axis) {a b c : Plane}

theorem ne : L.dir ≠ 0 := norm_pos_iff.mp (by rw [L.unit]; exact zero_lt_one)

def atPoint (p : Plane) := (vector L.origin p / L.dir).re
def On (p : Plane) : Prop := vector L.origin p = (L.atPoint p : ℂ) * L.dir

theorem coordinate {p : Plane} {t : ℝ} (e : vector L.origin p = (t : ℂ) * L.dir) :
    L.atPoint p = t := by
  rw [atPoint,e,mul_div_cancel_right₀ _ L.ne,Complex.ofReal_re]

theorem on_of {p : Plane} {t : ℝ} (e : vector L.origin p = (t : ℂ) * L.dir) : L.On p := by
  rw [On,L.coordinate e]; exact e

theorem difference (ha : L.On a) (hb : L.On b) :
    vector a b = ((L.atPoint b - L.atPoint a : ℝ) : ℂ) * L.dir := by
  rw [Complex.ofReal_sub,sub_mul,← show vector L.origin a = _ from ha,
    ← show vector L.origin b = _ from hb]
  exact (eq_sub_iff_add_eq.mpr (by rw [add_comm,vector_add]))

theorem extend (ha : L.On a) {t : ℝ} (e : vector a b = (t : ℂ) * L.dir) :
    L.On b ∧ L.atPoint b = L.atPoint a + t := by
  have he : vector L.origin b = ((L.atPoint a + t : ℝ) : ℂ) * L.dir := by
    rw [← vector_add L.origin a b,e,Complex.ofReal_add,add_mul,← show vector L.origin a = _ from ha]
  exact ⟨L.on_of he,L.coordinate he⟩

theorem inj (ha : L.On a) (hb : L.On b) (eq : L.atPoint a = L.atPoint b) : a = b := by
  apply vector_inj L.origin
  exact (show vector L.origin a = _ from ha).trans (eq.symm ▸ (show vector L.origin b = _ from hb).symm)

theorem length (ha : L.On a) (hb : L.On b) :
    |L.atPoint b - L.atPoint a| = Real.sqrt (sqDist a b) := by
  rw [← vector_norm,L.difference ha hb,norm_mul,L.unit,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem point_on (ha : L.On a) (hb : L.On b) (u : ℝ) :
    L.On (edgePoint a b u) ∧ L.atPoint (edgePoint a b u) =
      L.atPoint a + u * (L.atPoint b - L.atPoint a) := by
  apply L.extend ha
  rw [vector_edgePoint,L.difference ha hb,Complex.ofReal_mul,mul_assoc]

theorem between (ha : L.On a) (hb : L.On b) {t : ℝ}
    (ht : L.atPoint a < t ∧ t < L.atPoint b ∨ L.atPoint b < t ∧ t < L.atPoint a) :
    ∃ u : ℝ, (0 < u ∧ u < 1) ∧ L.atPoint (edgePoint a b u) = t := by
  refine ⟨(t-L.atPoint a)/(L.atPoint b-L.atPoint a),?_,?_⟩
  · rcases ht with ⟨lo,hi⟩|⟨lo,hi⟩
    · have h := sub_pos.mpr (lo.trans hi)
      exact ⟨div_pos (sub_pos.mpr lo) h,(div_lt_one h).mpr (by linarith)⟩
    have h := sub_neg.mpr (lo.trans hi)
    exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr hi) h,(div_lt_one_of_neg h).mpr (by linarith)⟩
  · have ne : L.atPoint b - L.atPoint a ≠ 0 := by rcases ht with h|h <;> linarith
    rw [(L.point_on ha hb _).2,div_mul_cancel₀ _ ne,add_sub_cancel]

/-- Orientation in an arclength coordinate fixes the directed ray. -/
theorem bearing (ha : L.On a) (hb : L.On b) (ne : a ≠ b) :
    (vector a b).arg = (if L.atPoint a < L.atPoint b then L.dir else -L.dir).arg := by
  rw [L.difference ha hb]
  split
  · exact Complex.arg_real_mul _ (sub_pos.mpr ‹_›)
  have lt := lt_of_le_of_ne (le_of_not_gt ‹_›) (fun eq => ne (L.inj ha hb eq.symm))
  simpa only [Complex.ofReal_neg,neg_mul,mul_neg,neg_neg] using
    Complex.arg_real_mul (-L.dir) (neg_pos.mpr (sub_neg.mpr lt))

theorem on_segment (ha : L.On a) (hb : L.On b) (hc : L.On c)
    (lo : L.atPoint a ≤ L.atPoint c) (hi : L.atPoint c ≤ L.atPoint b) :
    c ∈ segment ℝ a b := by
  rcases lo.eq_or_lt with e|lo
  · rw [← L.inj ha hc e]; exact left_mem_segment ..
  rcases hi.eq_or_lt with e|hi
  · rw [L.inj hc hb e]; exact right_mem_segment ..
  obtain ⟨t,⟨p,q⟩,e⟩ := L.between ha hb (.inl ⟨lo,hi⟩)
  rw [← SimplePolygonLocal.edgeSet_eq_segment]
  exact ⟨t,⟨p.le,q.le⟩,L.inj (L.point_on ha hb _).1 hc e⟩

end Axis

variable {K : Type*} [Fintype K] {Q : Option K → Set Plane} (w : Raw Q) (h : RayUnique w)
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data
local notation "σ" => follow w h

def backwards (x : X) : Axis where
  origin := w.edges.q x
  dir := -chord w x / (‖chord w x‖ : ℂ)
  unit := by
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      div_self (norm_ne_zero_iff.mpr (chord_ne w x))]

def OnEdge (L : Axis) (x : X) : Prop := L.On (w.edges.p x) ∧ L.On (w.edges.q x)

theorem backwards_spec (x : X) :
    OnEdge w (backwards w x) x ∧ (backwards w x).atPoint (w.edges.q x) <
      (backwards w x).atPoint (w.edges.p x) := by
  let L := backwards w x
  have start : L.On (w.edges.q x) := by
    apply L.on_of (t := 0)
    apply Complex.ext <;> simp [L,backwards,vector]
  have eq : vector (w.edges.q x) (w.edges.p x) = (‖chord w x‖ : ℂ) * L.dir := by
    have ne : (‖chord w x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (chord_ne w x)
    rw [vector_reverse]
    change -chord w x = _ * (-chord w x / (‖chord w x‖ : ℂ))
    rw [mul_comm, div_mul_cancel₀ _ ne]
  obtain ⟨fin,e⟩ := L.extend start eq
  refine ⟨⟨fin,start⟩,?_⟩
  change L.atPoint _ < L.atPoint _
  rw [e]
  exact lt_add_of_pos_right _ (norm_pos_iff.mpr (chord_ne w x))

theorem on_cycle (L : Axis) {x y : X} (hx : OnEdge w L x)
    (same : (σ).SameCycle x y) : OnEdge w L y := by
  apply along_cycle same hx
  intro i _ hi
  have hy : L.On (w.edges.p (σ i)) := by rw [follow_point]; exact hi.2
  obtain ⟨r,_,eq,_⟩ := follow_ratio w h i
  refine ⟨hy,(L.extend hy (t := r*(L.atPoint (w.edges.q i)-L.atPoint (w.edges.p i))) ?_).1⟩
  change chord w (σ i) = _
  rw [eq,chord,L.difference hi.1 hi.2,Complex.ofReal_mul,mul_assoc]

include h in
/-- When two directed intervals on the same line agree in direction,
overlap in their interiors forces the true edges to be identical. -/
theorem aligned_unique (L : Axis) (x y : X) (hx : OnEdge w L x) (hy : OnEdge w L y)
    (up : L.atPoint (w.edges.p x) < L.atPoint (w.edges.q x) ↔
          L.atPoint (w.edges.p y) < L.atPoint (w.edges.q y))
    {t : ℝ}
    (tx : L.atPoint (w.edges.p x) < t ∧ t < L.atPoint (w.edges.q x) ∨
          L.atPoint (w.edges.q x) < t ∧ t < L.atPoint (w.edges.p x))
    (ty : L.atPoint (w.edges.p y) < t ∧ t < L.atPoint (w.edges.q y) ∨
          L.atPoint (w.edges.q y) < t ∧ t < L.atPoint (w.edges.p y)) : x = y := by
  have dir : (chord w x).arg = (chord w y).arg := by
    rw [chord,chord,L.bearing hx.1 hx.2 (w.edges.edge x).1,
      L.bearing hy.1 hy.2 (w.edges.edge y).1]
    simp only [up]
  have late (i j : X) (a : OnEdge w L i) (b : OnEdge w L j)
      (d : (chord w i).arg = (chord w j).arg)
      (half : L.atPoint (w.edges.p i) ≤ L.atPoint (w.edges.p j) ∧
          L.atPoint (w.edges.p j) < L.atPoint (w.edges.q i) ∨
          L.atPoint (w.edges.q i) < L.atPoint (w.edges.p j) ∧
          L.atPoint (w.edges.p j) ≤ L.atPoint (w.edges.p i)) : i = j := by
    apply departure w h d
    · rw [SimplePolygonLocal.edgeSet_eq_segment]
      rcases half with e|e
      · exact L.on_segment a.1 a.2 b.1 e.1 e.2.le
      rw [segment_symm]
      exact L.on_segment a.2 a.1 b.1 e.1.le e.2
    intro e
    rw [e] at half
    simp at half
  rcases tx with ⟨a,b⟩|⟨a,b⟩ <;> rcases ty with ⟨c,d⟩|⟨c,d⟩
  · rcases le_total (L.atPoint (w.edges.p x)) (L.atPoint (w.edges.p y)) with l|l
    · exact late _ _ hx hy dir (.inl ⟨l,c.trans b⟩)
    exact (late _ _ hy hx dir.symm (.inl ⟨l,a.trans d⟩)).symm
  · exact ((c.trans d).asymm (up.mp (a.trans b))).elim
  · exact ((a.trans b).asymm (up.mpr (c.trans d))).elim
  rcases le_total (L.atPoint (w.edges.p x)) (L.atPoint (w.edges.p y)) with l|l
  · exact (late _ _ hy hx dir.symm (.inr ⟨c.trans b,l⟩)).symm
  exact late _ _ hx hy dir (.inr ⟨a.trans d,l⟩)

/-- One common arclength chart per orbit, with a descending
exterior occurrence whenever there is one. -/
structure Charts where
  line : X → Axis
  same : ∀ i j, (σ).SameCycle i j → line i = line j
  along : ∀ i, OnEdge w (line i) i
  outer : ∀ i, w.edges.owner i = none → ∃ j, (σ).SameCycle i j ∧
    w.edges.owner j = none ∧ (line j).atPoint (w.edges.q j) < (line j).atPoint (w.edges.p j)

theorem charts_exist : Nonempty (Charts w h) := by
  let R := Equiv.Perm.SameCycle.setoid (σ)
  let π : X → Quotient R := Quotient.mk R
  have eq (i j : X) : π i = π j ↔ (σ).SameCycle i j :=
    ⟨Quotient.exact,@Quotient.sound _ R i j⟩
  have choose (r : Quotient R) : ∃ j, π j = r ∧
      ((∃ i, π i = r ∧ w.edges.owner i = none) → w.edges.owner j = none) := by
    by_cases e : ∃ i, π i = r ∧ w.edges.owner i = none
    · obtain ⟨i,hi,ext⟩ := e
      exact ⟨i,hi,fun _ => ext⟩
    exact ⟨r.out,Quotient.out_eq _,fun h => (e h).elim⟩
  choose j hj ext using choose
  refine ⟨⟨fun i => backwards w (j (π i)),?_,?_,?_⟩⟩
  · intro i k e
    try dsimp only
    rw [(eq _ _).mpr e]
  · intro i
    exact on_cycle w h _ (backwards_spec w _).1 ((eq _ _).mp (hj (π i)))
  intro i hi
  refine ⟨j (π i),(eq _ _).mp (hj (π i)).symm,ext _ ⟨i,rfl,hi⟩,?_⟩
  try dsimp only
  rw [hj]
  exact (backwards_spec w _).2

namespace Charts
variable {w h} (A : Charts w h)

def pos (i : X) := (A.line i).atPoint (w.edges.p i)

theorem finish (i : X) : A.pos (σ i) = (A.line i).atPoint (w.edges.q i) := by
  rw [pos,follow_point,← A.same i (σ i) (Equiv.Perm.sameCycle_apply_right.mpr .rfl)]

theorem size (i : X) : |A.pos (σ i)-A.pos i| = Real.sqrt (sqDist (w.edges.p i) (w.edges.q i)) := by
  rw [A.finish]
  exact (A.line i).length (A.along i).1 (A.along i).2

theorem step_v (i : X) :
    chord w i = ((A.pos (σ i) - A.pos i : ℝ) : ℂ) * (A.line i).dir := by
  rw [A.finish]
  exact (A.line i).difference (A.along i).1 (A.along i).2

theorem steps_ne (i : X) : A.pos i ≠ A.pos (σ i) := by
  rw [A.finish]
  exact fun e => (w.edges.edge i).1 ((A.line i).inj (A.along i).1 (A.along i).2 e)

theorem banks : Banks (σ) A.pos := by
  have both (i j : X) (eq : (σ).SameCycle i j)
      (sign : A.pos i < A.pos (σ i) ↔ A.pos j < A.pos (σ j))
      {t : ℝ} (hi : A.pos i < t ∧ t < A.pos (σ i) ∨ A.pos (σ i) < t ∧ t < A.pos i)
      (hj : A.pos j < t ∧ t < A.pos (σ j) ∨ A.pos (σ j) < t ∧ t < A.pos j) : i = j := by
    have onj := A.along j
    simp only [A.finish] at sign hi hj
    simp only [pos,← A.same _ _ eq] at sign hi hj onj
    exact aligned_unique w h _ _ _ (A.along i) onj sign hi hj
  refine ⟨A.steps_ne,?_,?_⟩
  · intro i j same hi hj ij ji
    obtain ⟨t,lo,up⟩ := exists_between (show max (A.pos i) (A.pos j) <
      min (A.pos (σ i)) (A.pos (σ j)) from max_lt (lt_min hi ij) (lt_min ji hj))
    exact both _ _ same (iff_of_true hi hj) (.inl ⟨(max_lt_iff.mp lo).1,(lt_min_iff.mp up).1⟩)
      (.inl ⟨(max_lt_iff.mp lo).2,(lt_min_iff.mp up).2⟩)
  intro i j same hi hj ij ji
  obtain ⟨t,lo,up⟩ := exists_between (show max (A.pos (σ i)) (A.pos (σ j)) <
    min (A.pos i) (A.pos j) from max_lt (lt_min hi ij) (lt_min ji hj))
  exact both _ _ same (iff_of_false (not_lt.mpr hi.le) (not_lt.mpr hj.le))
    (.inr ⟨(max_lt_iff.mp lo).1,(lt_min_iff.mp up).1⟩)
    (.inr ⟨(max_lt_iff.mp lo).2,(lt_min_iff.mp up).2⟩)

theorem fold_iff (i : X) : Fold w h i ↔ Up (σ) A.pos i ≠ Up (σ) A.pos (σ i) := by
  obtain ⟨r,rne,e,iff⟩ := follow_ratio w h i
  have d := A.steps_ne i
  rw [A.step_v,A.step_v,← A.same i (σ i) (Equiv.Perm.sameCycle_apply_right.mpr .rfl),
    ← mul_assoc,← Complex.ofReal_mul] at e
  have scale := Complex.ofReal_injective (mul_right_cancel₀ (A.line i).ne e)
  rw [← iff]
  unfold Up
  rw [← sub_pos (b := A.pos i),← sub_pos (b := A.pos (σ i)),scale,ne_eq,eq_iff_iff]
  have ne := sub_ne_zero.mpr d.symm
  rcases lt_or_gt_of_ne rne with a|a <;> rcases lt_or_gt_of_ne ne with b|b <;>
    simp [mul_pos_iff,a,b,not_lt.mpr a.le,not_lt.mpr b.le]

theorem order (x : X) :
    ∃ i j, (σ).SameCycle x i ∧ (σ).SameCycle x j ∧ i ≠ j ∧
      Peak (σ) A.pos i ∧ Peak (σ) (-A.pos) j ∧
      ∀ k, (σ).SameCycle x k → (Fold w h k ↔ k = i ∨ k = j) := by
  obtain ⟨i,j,hi,hj,ne,u,v,turn⟩ := A.banks.turns x
  exact ⟨i,j,hi,hj,ne,u,v,fun k hk => (A.fold_iff k).trans (turn k hk)⟩

end Charts

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/CornerMotion.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.Straight
-- import hoisted: import PolygonDissection.Research.RowGraph.Motion
-- import hoisted: import PolygonDissection.Research.RowGraph.SideTrace

/-! # Rigid transport of angles via the two true edges

Interior angles can be reflex. A motion of a single face gives a
correspondence of **ordered** neighbouring true corners, reversing
the pair exactly when the linear part reverses orientation.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry LeafAngleSupply
open LeafTrueRuns LeafActualCongruence LeafTrueEdges LeafRigidOrientation Aligned
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type*} [Fintype K] {Q : Option K → Set Plane} (w : Raw Q)
local notation "D" => w.data
local notation "X" => Corner w.data

theorem chord_angle (i : X) :
    rawAngle D (truePerm D i).val =
      DirectedAngle.turn (vector (w.edges.q i) (w.edges.q (truePerm D i)))
        (vector (w.edges.q i) (w.edges.p i)) := by
  change _ = DirectedAngle.turn (vector (w.edges.p (truePerm D i)) _) _
  have arg : (vector (w.edges.q i) (w.edges.p i)).arg = (ray D (germ w (i,true))).arg :=
    germ_ray w (i,true)
  unfold rawAngle sectorAngle DirectedAngle.turn
  rw [first_ray w (truePerm D i),arg]
  rfl


/-- The remote endpoints of the two sides incident to a true corner. -/
def previous (i : X) := w.edges.p ((truePerm D).symm i)

theorem turn_at (i : X) : rawAngle D i.val =
    DirectedAngle.turn (vector (w.edges.p i) (w.edges.q i))
      (vector (w.edges.p i) (previous w i)) := by
  obtain ⟨x,rfl⟩ := (truePerm D).surjective i
  rw [previous,Equiv.symm_apply_apply,chord_angle]
  rfl

theorem previous_ne (i : X) : w.edges.p i ≠ previous w i := by
  obtain ⟨x,rfl⟩ := (truePerm D).surjective i
  rw [previous,Equiv.symm_apply_apply]
  exact (w.edges.edge x).1.symm

/-- Locate an edge by either of its ends on a specified face. -/
theorem outgoing {i j : X} (own : w.edges.owner j = w.edges.owner i) (z : w.edges.p j = w.edges.p i) :
    w.edges.q j = w.edges.q i :=
  congrArg w.edges.q (Subtype.ext (LeafRawBridge.raw_owner_start_injective D _ _ own z))

theorem incoming {i j : X} (own : w.edges.owner j = w.edges.owner i) (z : w.edges.q j = w.edges.p i) :
    w.edges.p j = previous w i := by
  have e : truePerm D j = i := Subtype.ext
    (LeafRawBridge.raw_owner_start_injective D _ _ ((nextTrue_owner _ _).trans own) z)
  rw [previous,← e,Equiv.symm_apply_apply]

open Secant CellOrientation GeometricSubdivision

/-- The midpoint sample stored on the first cell fixes the inside of the
whole true edge, even at a subdivision vertex of another face. -/
theorem true_left (x : X) (t : ℝ) (lo : 0 < t) (hi : t < 1) :
    SideAt (Q (w.edges.owner x)) (w.edges.p x) (w.edges.q x)
      (edgePoint (w.edges.p x) (w.edges.q x) t) true := by
  have e := w.edges.edge x
  obtain ⟨k,hk,x₁,x₂,_,_⟩ := LeafTrueRunSegments.trueRun_chord D w.vertices w.size
    w.distinct w.boundary w.intersections w.exactParams w.vertex_mem _ (trueRun_spec D x).1 rfl
  let u := min 1 k / 2
  have pos : 0 < u := half_pos (lt_min one_pos hk)
  have small : u < 1 := (half_lt_self (lt_min one_pos hk)).trans_le (min_le_left _ _)
  have short : u < k := (half_lt_self (lt_min one_pos hk)).trans_le (min_le_right _ _)
  refine along_segment e.1 e.2.2.2.1 e.2.2.2.2
    (inside_point _ (div_pos pos hk) ((div_lt_one hk).mpr short)) ?_ _ (inside_point _ lo hi)
  change SideAt _ (w.data.start x.val) (w.data.start (nextTrue D x).val)
    (edgePoint (w.data.start x.val) (w.data.start (nextTrue D x).val) _) _
  rw [nextTrue_point]
  have eq : edgePoint (w.data.start x.val) (w.data.finish (trueLast D x)) (u/k) =
      edgePoint (w.data.start x.val) (w.data.finish x.val) u := by
    apply Prod.ext <;> dsimp [edgePoint] <;> simp only [x₁,x₂] <;> field_simp <;> ring
  rw [eq]
  exact sideAt_scale _ _ _ _ _ k hk x₁ x₂ _ (cell_left D w.vertices w.size w.distinct
    w.boundary w.intersections w.exactParams w.vertex_mem x.val u pos small)

variable {R : Option K → Set Plane} (s : Raw R)

theorem oriented_image (g : RigidMotion) (x : X) (y : Corner s.data)
    (move : g.toEquiv '' Q (w.edges.owner x) = R (s.edges.owner y))
    (e : sameEnds (g.toEquiv (w.edges.p x)) (g.toEquiv (w.edges.q x))
      (s.edges.p y) (s.edges.q y)) :
    (s.edges.p y,s.edges.q y) = if orientation g = 1
      then (g.toEquiv (w.edges.p x),g.toEquiv (w.edges.q x))
      else (g.toEquiv (w.edges.q x),g.toEquiv (w.edges.p x)) := by
  have h := sideAt_image g _ _ _ _ (true_left w x (1/2) (by norm_num) (by norm_num))
  rw [move,← LeafRawBridge.mix_eq_edgePoint,ProblemNormalization.rigid_preserves_mix,
    LeafRawBridge.mix_eq_edgePoint] at h
  have k := true_left s y (1/2) (by norm_num) (by norm_num)
  rcases e with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b] at h ⊢
    rw [if_pos (of_decide_eq_true (sideAt_unique _ _ _ _ (s.edges.edge y).1 _ _ h k))]
  rw [a,b] at h ⊢
  have rev := sideAt_reverse _ _ _ _ true k
  rw [show edgePoint (s.edges.p y) (s.edges.q y) (1/2) =
    edgePoint (s.edges.q y) (s.edges.p y) (1/2) by ext <;> simp [edgePoint] <;> ring] at rev
  rw [if_neg (of_decide_eq_false (sideAt_unique _ _ _ _ (s.edges.edge y).1.symm _ _ h rev))]

theorem mapped_edge (g : RigidMotion) (u : X) (z : Option K)
    (e : g.toEquiv '' Q (w.edges.owner u) = R z) :
    ∃ v, s.edges.owner v = z ∧
      (s.edges.p v,s.edges.q v) = if orientation g = 1
        then (g.toEquiv (w.edges.p u),g.toEquiv (w.edges.q u))
        else (g.toEquiv (w.edges.q u),g.toEquiv (w.edges.p u)) := by
  have t := (trueEdge_image_iff g _ _ _).mpr (w.edges.edge u)
  rw [e] at t
  obtain ⟨v,o,h⟩ := s.edges.covers _ _ _ t
  refine ⟨v,o,?_⟩
  exact oriented_image w s g u v (e.trans (congrArg R o.symm))
    (sameEnds_symm h)

/-- The two neighbours, not just their distances or their cosine.
Only the face containing this corner has to move. -/
theorem neighbor_image (g : RigidMotion) (a : X) (b : Corner s.data)
    (e : g.toEquiv '' Q (w.edges.owner a) = R (s.edges.owner b))
    (z : g.toEquiv (w.edges.p a) = s.edges.p b) :
    (s.edges.q b,previous s b) = if orientation g = 1
      then (g.toEquiv (w.edges.q a),g.toEquiv (previous w a))
      else (g.toEquiv (previous w a),g.toEquiv (w.edges.q a)) := by
  let d := (truePerm D).symm a
  have eq : w.edges.q d = w.edges.p a :=
    congrArg w.edges.p ((truePerm D).apply_symm_apply a)
  have od : w.edges.owner d = w.edges.owner a := (nextTrue_owner D d).symm.trans
    (congrArg w.edges.owner ((truePerm D).apply_symm_apply a))
  obtain ⟨i,oi,u⟩ := mapped_edge w s g a _ e
  obtain ⟨j,oj,v⟩ := mapped_edge w s g d (s.edges.owner b) (by rw [od]; exact e)
  rw [eq,z] at v
  rw [z] at u
  by_cases h : orientation g = 1
  · rw [if_pos h] at u v ⊢
    exact Prod.ext ((outgoing s oi (congrArg Prod.fst u)).symm.trans (congrArg Prod.snd u))
      ((incoming s oj (congrArg Prod.snd v)).symm.trans (congrArg Prod.fst v))
  rw [if_neg h] at u v ⊢
  exact Prod.ext ((outgoing s oj (congrArg Prod.fst v)).symm.trans (congrArg Prod.snd v))
    ((incoming s oi (congrArg Prod.snd u)).symm.trans (congrArg Prod.fst u))

theorem angle_image (g : RigidMotion) (a : X) (b : Corner s.data)
    (e : g.toEquiv '' Q (w.edges.owner a) = R (s.edges.owner b))
    (z : g.toEquiv (w.edges.p a) = s.edges.p b) :
    rawAngle D a.val = rawAngle s.data b.val := by
  have t := neighbor_image w s g a b e z
  have u := Aligned.vector_ne (w.edges.edge a).1
  have v := Aligned.vector_ne (previous_ne w a)
  have d : axis g ≠ 0 := norm_pos_iff.mp (by rw [axis_norm];norm_num)
  rw [turn_at,turn_at]
  by_cases h : orientation g = 1
  · rw [if_pos h,Prod.mk.injEq] at t
    rw [t.1,t.2,← z,affine,affine,if_pos h,if_pos h,DirectedAngle.turn_mul _ _ _ d u v]
  rw [if_neg h,Prod.mk.injEq] at t
  rw [t.1,t.2,← z,affine,affine,if_neg h,if_neg h,
    DirectedAngle.turn_mul _ _ _ d (by simpa using v) (by simpa using u),DirectedAngle.turn_conj]

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/OrientedCells.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.PolygonDomains
-- import hoisted: import PolygonDissection.Research.RowGraph.EdgeContacts

/-! # Orient the actual subdivision using the common axes of the vertex links -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open CellOrientation Set DirectedCells CellIncidence CellEdgeGraph
open scoped Classical BigOperators Real
noncomputable section

variable {I : Type*} {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
  {V : Finset Plane}
  (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
  (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
  (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
    (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
    (x = v i l ∨ x = v i (ProblemStatement.next l)))
  (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
    edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
  (mem : ∀ i k, v i k ∈ V)
  (hc : ∀ i, IsClosed (Q i)) (hr : ∀ i, closure (interior (Q i)) = Q i)
  (hd : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j)))

/-- Refining any cyclic list of raw sides preserves transitivity:
the lexicographic key increases except at the last reset to zero. -/
theorem walk_cells {m : ℕ} {s : Fin m → Finset ℝ} (σ : Equiv.Perm (FaceCell s))
    (edge : ∀ d, startKey (σ d) = endKey d) (x y) :
    ∃ n : ℕ, (σ : FaceCell s → FaceCell s)^[n] x = y := by
  let key (d : FaceCell s) := toLex (startKey d)
  have wrap (d) (h : key (σ d) ≤ key d) :
      (startKey (σ d)).1.val = 0 ∧ (startKey (σ d)).2 = 0 := by
    unfold key at h
    rw [edge,endKey] at h ⊢
    split_ifs at h ⊢
    · have t : (ProblemStatement.next d.1).val = 0 := by
        have pos := d.1.isLt
        by_cases e : d.1.val + 1 < m
        · exact False.elim (not_lt_of_ge h (Prod.Lex.left _ _
            (show d.1 < ProblemStatement.next d.1 from
              Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (Nat.mod_eq_of_lt e).symm)))
        change (d.1.val + 1) % m = 0
        rw [show d.1.val + 1 = m by omega,Nat.mod_self]
      exact ⟨t,rfl⟩
    · exact False.elim (not_lt_of_ge h (Prod.Lex.right _ d.2.property.1))
  have one : ∀ a b, key (σ a) ≤ key a → key (σ b) ≤ key b → a = b := by
    intro a b u v
    exact σ.injective (startKey_injective s (Prod.ext
      (Fin.ext ((wrap a u).1.trans (wrap b v).1.symm)) ((wrap a u).2.trans (wrap b v).2.symm)))
  have e : σ.SameCycle x y := (constant_of_one_descent σ key one (σ.SameCycle x)
    (fun _ => propext Equiv.Perm.sameCycle_apply_right) x y).mp (.refl _ _)
  obtain ⟨n,e⟩ := e.exists_nat_pow_eq
  exact ⟨n,by rwa [Equiv.Perm.coe_pow] at e⟩

include hn hv hb hs hex mem hc hr hd

/-- Supply the orientation and twin involution independently, then
use the standard face successor and the endpoint uniqueness of the
existing cell library. This also covers unbounded faces. -/
theorem cells [Finite I] (cover : (⋃ i, Q i) = univ) :
    Nonempty (Data n v s Q) := by
  obtain ⟨τ,inv,twin⟩ := twins hn hv hb hs hex mem hc hr hd cover
  choose bit side using fun i => orientation (Q i) (v i) (hn i) (hv i) (hb i) (hs i) (hc i) (hr i)
  have bound (i k t) (m : t ∈ s i k) : 0 ≤ t ∧ t ≤ 1 :=
    ⟨((hex i k t).mp m).1,((hex i k t).mp m).2.1⟩
  have faces (i) :
      ∃ σ : Equiv.Perm (FaceCell (s i)),
        (∀ d, directedStart (v i) (bit i) (σ d) = directedEnd (v i) (bit i) d) ∧
        Function.Injective (directedStart (v i) (bit i) : FaceCell (s i) → Plane) ∧
        ∀ a b, ∃ m : ℕ, (σ : FaceCell (s i) → FaceCell (s i))^[m] a = b := by
    obtain ⟨f,h⟩ := face_successor (s i)
      (fun k => (hex i k 0).mpr ⟨le_rfl,zero_le_one,by simpa [edgePoint] using mem i k⟩)
      (fun k => (hex i k 1).mpr ⟨zero_le_one,le_rfl,by
        simpa [edgePoint] using mem i (ProblemStatement.next k)⟩) (bound i)
    exact orient_face _ _ _ f (face_successor_endpoint (v i) f h)
      (startPoint_injective (v i) (hn i) (hv i) (hs i) (s i) (bound i))
      (walk_cells f h)
  choose g endpoint inj cyc using faces
  have left i := cell_left_germ (Q i) (v i) (s i) (bit i) (bound i) (side i)
  have ne i := directed_endpoints_ne (v i) (hn i) (hv i) (bit i) (s := s i)
  refine ⟨⟨bit,g,τ,inv,fun d => (twin d).2.2,fun d => (twin d).2.1,endpoint,inj,cyc,left,ne,?_⟩⟩
  intro d
  exact left_germs_force_swap _ _ _ _ _ _ (ne _ (τ d).2)
    (by rw [directed_endpoint_set,directed_endpoint_set]
        exact occurrence_endpoint_pair v s V hex (τ d) d (twin d).2.1)
    (hd (twin d).2.2) (left _ (τ d).2) (left _ d.2)

end
end PolygonDissection.Research.RowGraph.Secant
end

section
-- Source: PolygonDissection/Research/RowGraph/RadialSectors.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.SideSupport

/-! # Covering a regular convex hull by radial triangles

A maximum of the real parts in the finitely many frames selects a
sector containing the specified point. The sign of its ordinate
selects the preceding or following side, also on a shared radius.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}


theorem convex (c a : ℂ) (n : ℕ) : Convex ℝ (polygon c a n) := convex_convexHull _ _

theorem compact (c a : ℂ) (n : ℕ) : IsCompact (polygon c a n) :=
  (Set.finite_range _).isCompact_convexHull ℝ

theorem vertex_mem (c a : ℂ) (i : Fin n) : vertex c a n i ∈ polygon c a n :=
  subset_convexHull ℝ _ ⟨i,rfl⟩

theorem center_mem (c a : ℂ) (h : 3 ≤ n) : pt c ∈ polygon c a n := by
  have hn : 0 < n := by omega
  have z : ∑ i : Fin n, step n ^ i.val = 0 :=
    (Fin.sum_univ_eq_sum_range _ _).trans ((step_primitive hn).geom_sum_eq_zero (by omega))
  have eq : ∑ i : Fin n, (n:ℝ)⁻¹ • vertex c a n i = pt c := by
    apply coord_injective
    rw [← Finset.smul_sum,coord_smul,coord_sum,coord_pt]
    simp only [vertex,radial,coord_pt,Finset.sum_add_distrib,← Finset.mul_sum,z,mul_zero,
      add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    rw [inv_mul_cancel_left₀ (by exact_mod_cast hn.ne')]
  rw [← eq]
  apply (convex ..).sum_mem _ _ (fun i _ => vertex_mem c a i)
  · intro i _
    positivity
  simp [nsmul_eq_mul,hn.ne']

theorem frame_prev (c a : ℂ) (i : Fin n) (p : Plane) :
    frame c a i p = step n * frame c a (ProblemStatement.next i) p := by
  rw [frame_next,← mul_assoc,mul_comm (step n),unit_cancel (u := step n) (rot_norm _),one_mul]

theorem first_half {u z : ℂ} (hu : ‖u‖ = 1) (hs : 0 < u.im)
    (b : 0 ≤ z.im) (h : (conj u * z).re ≤ z.re) : (conj u * z).im ≤ 0 := by
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] at h ⊢
  have k := sub_pos.mpr (unit_re_lt hu hs)
  apply le_of_mul_le_mul_left _ k
  have f := mul_le_mul_of_nonneg_left h hs.le
  have g := congrArg (fun x => x*z.im) (unit_sum hu)
  try dsimp at g
  nlinarith only [f,g,mul_nonneg k.le b]

theorem other_half {u z : ℂ} (hu : ‖u‖ = 1) (hs : 0 < u.im)
    (b : z.im ≤ 0) (h : (u * z).re ≤ z.re) : 0 ≤ (u * z).im := by
  have p := first_half (z := conj z) hu hs (by simpa using b) (by rwa [← map_mul,Complex.conj_re])
  simpa only [← map_mul,Complex.conj_im,neg_nonpos] using p

theorem sector (h : 3 ≤ n) (c a : ℂ) (p : Plane) : ∃ i : Fin n,
    0 ≤ (frame c a i p).im ∧ (frame c a (ProblemStatement.next i) p).im ≤ 0 := by
  obtain ⟨i,_,best⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin n => (frame c a i p).re) ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  rcases le_total 0 (frame c a i p).im with pos|neg
  · have e := best (ProblemStatement.next i) (Finset.mem_univ _)
    rw [frame_next] at e
    exact ⟨i,pos,by rw [frame_next]; exact first_half (rot_norm _) (step_pos h) pos e⟩
  obtain ⟨j,rfl⟩ := (finRotate n).surjective i
  rw [SimplePolygonLocal.rotate_eq_next] at best neg
  have pre := best j (Finset.mem_univ _)
  rw [frame_prev c a j] at pre
  exact ⟨j,by rw [frame_prev]; exact other_half (rot_norm _) (step_pos h) neg pre,neg⟩

theorem expand {u z : ℂ} (hs : 0 < u.im) :
    z = (↑(-(conj u * z).im / u.im) : ℂ) + (↑(z.im / u.im) : ℂ) * u ∧
    -(conj u * z).im / u.im + z.im / u.im = normal u z := by
  constructor
  · apply Complex.ext <;>
      simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    · field_simp
      ring
    simp [div_mul_cancel₀ _ hs.ne']
  simp only [normal,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  field_simp
  ring

theorem triangle_mem {p q r : Plane} {X : Set Plane}
    (h : Convex ℝ X) (hp : p ∈ X) (hq : q ∈ X) (hr : r ∈ X)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (sum : x+y ≤ 1) :
    x • p + y • q + (1-(x+y)) • r ∈ X := by
  let f : Fin 3 → Plane := ![p,q,r]
  let w : Fin 3 → ℝ := ![x,y,1-(x+y)]
  have pos (j) (_ : j ∈ Finset.univ) : 0 ≤ w j := by
    fin_cases j
    · exact hx
    · exact hy
    exact sub_nonneg.mpr sum
  have mem (j) (_ : j ∈ Finset.univ) : f j ∈ X := by
    fin_cases j
    · exact hp
    · exact hq
    exact hr
  have eq : ∑ j, w j = 1 := by
    rw [Fin.sum_univ_three]
    exact add_sub_cancel _ _
  have h' := h.sum_mem pos eq mem
  rw [Fin.sum_univ_three] at h'
  exact h'

theorem radial_triangle (ha : a ≠ 0) (i : Fin n) {p : Plane} {x y : ℝ}
    (e : frame c a i p = (x:ℂ) + (y:ℂ)*step n) :
    p = x • vertex c a n i + y • vertex c a n (ProblemStatement.next i) +
      (1-(x+y)) • pt c := by
  apply coord_injective
  rw [frame_coord ha c i p,e,coord_add,coord_add,coord_smul,coord_smul,coord_smul,
    vertex,vertex,coord_pt,coord_pt,coord_pt,radial_next]
  push_cast
  ring

theorem mem_iff (ha : a ≠ 0) (h : 3 ≤ n) (p : Plane) :
    p ∈ polygon c a n ↔ ∀ i : Fin n, wall c a i p ≤ 1 := by
  refine ⟨fun hp i => wall_le ha h _ hp,?_⟩
  intro all
  obtain ⟨i,lo,hi⟩ := sector h c a p
  rw [frame_next] at hi
  obtain ⟨e,sum⟩ := expand (z := frame c a i p) (step_pos h)
  rw [radial_triangle ha i e]
  exact triangle_mem (convex c a n) (vertex_mem c a i) (vertex_mem c a (ProblemStatement.next i))
    (center_mem c a h)
    (div_nonneg (neg_nonneg.mpr hi) (step_pos h).le)
    (div_nonneg lo (step_pos h).le) (sum.trans_le (all i))

theorem inside (ha : a ≠ 0) (h : 3 ≤ n) {p : Plane}
    (lt : ∀ i : Fin n, wall c a i p < 1) : p ∈ interior (polygon c a n) := by
  let S (i : Fin n) := {x | wall c a i x < 1}
  have op : IsOpen (⋂ i, S i) :=
    isOpen_iInter_of_finite fun i => isOpen_lt (continuous_wall c a i) continuous_const
  have sub : (⋂ i, S i) ⊆ polygon c a n := by
    intro x hx
    exact (mem_iff ha h _).mpr (fun i => (show wall c a i x < 1 from Set.mem_iInter.mp hx i).le)
  exact interior_maximal sub op (Set.mem_iInter.mpr lt)

theorem center_inside (c : ℂ) (ha : a ≠ 0) (h : 3 ≤ n) :
    pt c ∈ interior (polygon c a n) :=
  inside ha h (fun i => by simp [wall,normal,frame])

end
end PolygonDissection.Research.RowGraph.RegularHull
end

section
-- Source: PolygonDissection/Research/Filling/Frontier.lean
-- import hoisted: import PolygonDissection.Research.Filling.Envelope
-- import hoisted: import PolygonDissection.Research.Filling.Circuit

/-! # Only one interior component can approach a generic boundary point -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

theorem point_off_finite (op : IsOpen U) (z : U.Nonempty) (sub : U ⊆ F) (c : IsCompact F)
    (S : Finset Plane) : ∃ p ∈ frontier U, p ∉ S := by
  apply RowGraph.Secant.frontier_escapes op z _ S.countable_toSet
  intro e
  exact c.ne_univ (univ_subset_iff.mp (e ▸ closure_minimal sub c.isClosed))

/-- Away from its finite set of vertices, a segment graph lies
locally in one straight line. The covering segments may overlap. -/
theorem local_segment (D : SegmentGraph U) (hx : x ∈ U) (v : x ∉ D.verts) :
    ∃ a b : Plane, ∃ r > (0:ℝ), Metric.ball x r ∩ U ⊆ segment ℝ a b := by
  obtain ⟨a,b,_,h⟩ := local_line D hx v
  obtain ⟨r,hr,t⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨a,b,r,hr,fun _ m => t m.1 m.2⟩

/-- An exterior and two different interior components cannot all
approach the same point of a single boundary segment. -/
theorem one_side (D : SegmentGraph (frontier F)) (cl : IsClosed F)
    (fr : p ∈ frontier F) (v : p ∉ D.verts)
    (u : IsOpen U) (ui : U ⊆ interior F) (up : p ∈ closure U)
    (w : IsOpen V) (wi : V ⊆ interior F) (wp : p ∈ closure V) :
    ∃ C ⊆ interior F, IsPreconnected C ∧ (U ∩ C).Nonempty ∧ (V ∩ C).Nonempty := by
  obtain ⟨C,s,c,h⟩ := shared_patch D cl fr v (closure_mono ui up)
  exact ⟨C,s,c.isPreconnected,h U ui u up,h V wi w wp⟩

/-- It suffices for a connected subset of the interior to see the
entire frontier. Neither openness of the subset nor boundedness
of the closed region is required. -/
theorem connected_of_trace (cl : IsClosed F) (proper : F ≠ univ)
    (D : SegmentGraph (frontier F)) (conn : IsConnected U) (sub : U ⊆ interior F)
    (see : frontier F ⊆ closure U) : IsConnected (interior F) := by
  obtain ⟨x,hx⟩ := conn.1
  let C := connectedComponentIn (interior F)
  have sees := see.trans (closure_mono (conn.2.subset_connectedComponentIn hx sub))
  have op (y) : IsOpen (C y) := isOpen_interior.connectedComponentIn
  have s (y) : C y ⊆ interior F := connectedComponentIn_subset _ _
  suffices C x = interior F by
    exact this ▸ (isConnected_connectedComponentIn_iff.mpr (sub hx))
  apply Subset.antisymm (s x)
  intro y hy
  have proper' : closure (C y) ≠ univ := fun h =>
    proper (univ_subset_iff.mp (h ▸ closure_minimal ((s y).trans interior_subset) cl))
  obtain ⟨p,fr,off⟩ := RowGraph.Secant.frontier_escapes (op y)
    ⟨_,mem_connectedComponentIn hy⟩ proper' D.verts.countable_toSet
  have pf := frontier_interior_subset (boundary_component isOpen_interior y fr)
  obtain ⟨B,out,cb,⟨z,zu,zb⟩,w,wv,wb⟩ := one_side D cl pf off (op x) (s x)
    (sees pf) (op y) (s y) fr.1
  have eq := connectedComponentIn_eq zu
  rw [show C x = _ from eq]
  have b := cb.subset_connectedComponentIn zb out wb
  rw [connectedComponentIn_eq b,← connectedComponentIn_eq wv]
  exact mem_connectedComponentIn hy

theorem connected_interior (c : IsCompact F) (b : PolygonalBoundary F)
    (_op : IsOpen U) (conn : IsConnected U) (sub : U ⊆ interior F)
    (see : frontier F ⊆ closure U) : IsConnected (interior F) := by
  obtain ⟨n,a,d,eq⟩ := b
  obtain ⟨D⟩ : Nonempty (SegmentGraph (frontier F)) := eq.symm ▸ segment_graph a d
  exact connected_of_trace c.isClosed c.ne_univ D conn sub see

theorem Envelope.connected (e : Envelope A F) (reg : core A = A)
    (conn : IsConnected (interior A)) (poly : PolygonalBoundary F) :
    IsConnected (interior F) :=
  connected_interior e.compact poly isOpen_interior conn
    (interior_mono e.subset) (e.boundary.trans reg.symm.subset)

theorem Envelope.simple (e : Envelope A F) (reg : core A = A)
    (conn : IsConnected (interior A)) (b : SegmentCover (frontier A)) :
    SimplePolygon F := by
  obtain ⟨_,a,d,eq⟩ := e.polygonal reg b
  obtain ⟨D⟩ : Nonempty (SegmentGraph (frontier F)) := eq.symm ▸ segment_graph a d
  have inside := connected_of_trace e.compact.isClosed e.compact.ne_univ D conn
    (interior_mono e.subset) (e.boundary.trans reg.symm.subset)
  exact ⟨e.compact,inside.nonempty,circuit_boundary (e.regular reg) inside e.outside D⟩

end
end PolygonDissection.Research.Filling
end

section
-- Source: PolygonDissection/Research/RowGraph/AngularEuler.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.AngularConnectivity
-- import hoisted: import PolygonDissection.Research.RowGraph.OrientedCells

/-! # Euler surplus by counting the same turns by vertex and by face -/
namespace PolygonDissection.Research.RowGraph.Secant
open ProblemStatement GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open DirectedCells CellIncidence CellEdgeGraph CellAngularFiber
open LeafAngleSupply LeafIncidentRays DirectedAngle Aligned
open scoped Classical BigOperators Real
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ} {Q : I → Set Plane}
  (D : Data n v s Q) (V : Finset Plane)
  (hn : ∀ i, 3 ≤ n i) (hv : ∀ i, Function.Injective (v i))
  (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
  (hs : ∀ i k l, k ≠ l → ∀ x ∈ ProblemStatement.edge (v i) k ∩ ProblemStatement.edge (v i) l,
    (x = v i k ∨ x = v i (ProblemStatement.next k)) ∧
    (x = v i l ∨ x = v i (ProblemStatement.next l)))
  (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
    edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)
  (mem : ∀ i k, v i k ∈ V)
  (hd : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j)))

open CellKernelCount LeafRawPlacement CommonEdgeOwners

include hn hv hb hs hex mem hd in
/-- Each vertex accounts for one half-turn per incidence, less one
full turn. Flat sectors and subdivisions cancel automatically. -/
theorem vertex_sum (range : Set.range D.start = (↑V : Set Plane)) :
    ∑ i, curvatureSum D i = (∑ p : ↥V, (degree D p.val - 2) : ℕ) * π := by
  have maps : ∀ d ∈ Finset.univ, D.start d ∈ V := fun d _ =>
    show D.start d ∈ (V : Set Plane) by rw [← range]; exact Set.mem_range_self d
  have expand : ∑ i, curvatureSum D i = ∑ d, (π - rawAngle D d) :=
    (Fintype.sum_sigma (fun d : Occurrence n s => π - rawAngle D d)).symm
  rw [expand,← Finset.sum_fiberwise_of_maps_to maps,← Finset.sum_subtype V (p := (· ∈ V))
    (fun _ => Iff.rfl) (fun p => degree D p - 2), Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have m : p ∈ Set.range D.start := by rw [range]; exact hp
  obtain ⟨a,ha⟩ := m
  letI : Nonempty (Fiber D p) := ⟨⟨a,ha⟩⟩
  have l := angle_sum D V hn hv hb hs hex mem hd p
  have e : degree D p = Fintype.card (Fiber D p) := by
    rw [degree_eq_card,Nat.card_eq_fintype_card]
  rw [Finset.sum_subtype _ (p := fun d => D.start d = p) (by simp),
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.cast_sub (degree_ge_two D p a ha),e,Nat.cast_ofNat]
  change _ - ∑ d : Fiber D p, sectorAngle D p d = _
  rw [l,sub_mul]

/-- Put the closed exterior back in the finite cover, using only
closedness and regularity. No polygon hypothesis is needed here. -/
theorem exterior_cover {I : Type*} (H : Set Plane) (P : I → Set Plane)
    (cl : IsClosed H) (reg : closure (interior H) = H)
    (c : ∀ i, IsClosed (P i)) (r : ∀ i, closure (interior (P i)) = P i)
    (cov : (⋃ i, P i) = H) (dis : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))) :
    (∀ i, IsClosed (withExterior H P i)) ∧
    (∀ i, closure (interior (withExterior H P i)) = withExterior H P i) ∧
    (⋃ i, withExterior H P i) = Set.univ ∧
    Pairwise (fun i j => Disjoint (interior (withExterior H P i)) (interior (withExterior H P j))) := by
  have e := exterior_data H cl reg
  have d (i) : Disjoint (interior (withExterior H P none)) (interior (P i)) := by
    change Disjoint (interior (interior H)ᶜ) _
    rw [e.1]
    exact disjoint_compl_left.mono_right (interior_subset.trans (cov ▸ Set.subset_iUnion P i))
  refine ⟨fun i => Option.rec isOpen_interior.isClosed_compl c i,
    fun i => Option.rec e.2.1 r i,Set.eq_univ_of_forall fun x => ?_,?_⟩
  · apply Set.mem_iUnion.mpr
    by_cases h : x ∈ H
    · obtain ⟨j,m⟩ := Set.mem_iUnion.mp (cov ▸ h)
      exact ⟨some j,m⟩
    exact ⟨none,fun t => h (interior_subset t)⟩
  rintro (_|i) (_|j) ne
  · exact (ne rfl).elim
  · exact d j
  · exact (d i).symm
  exact dis (fun t => ne (congrArg some t))

theorem outside_frontier {I : Type*} {H : Set Plane} {P : I → Set Plane} (s : SimplePolygon H) :
    frontier (withExterior H P none) = frontier H :=
  (exterior_data H s.1.isClosed (simple_regular _ s)).2.2

variable {K : Type*} [Fintype K]

/-- The angle proof of Euler for a finite exact cover of a Jordan
polygon. It uses no connectivity premise on the graph of cells. -/
theorem dissection (H : Set Plane) (P : K → Set Plane) (hH : SimplePolygon H)
    (hp : ∀ i, SimplePolygon (P i)) (cov : (⋃ i, P i) = H)
    (dis : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))) :
    ∃ w : Raw (withExterior H P),
      (∑ p : ↥w.vertices, (degree w.data p.val - 2)) + 2 = 2 * Fintype.card K := by
  have boundary (i : Option K) : SimpleBoundary (withExterior H P i) := by
    cases i with
    | some j => exact (hp j).2.2
    | none =>
      obtain ⟨n,hn,v,hv,hb,hs⟩ := hH.2.2
      exact ⟨n,hn,v,hv,(outside_frontier hH).trans hb,hs⟩
  choose n hn v hv hb hs using boundary
  obtain ⟨s,hex⟩ := all_exact_subdivisions n v hn hv
  let V := Finset.univ.biUnion (fun i => Finset.univ.image (v i))
  have mem (i) (j) : v i j ∈ V :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  obtain ⟨hc,hr,cover,hd⟩ := exterior_cover H P hH.1.isClosed
    (simple_regular _ hH) (fun i => (hp i).1.isClosed) (fun i => simple_regular _ (hp i)) cov dis
  obtain ⟨D⟩ := cells hn hv hb hs hex mem hc hr hd cover
  have range := start_range_eq D hb hex
  have rot := rotation D V hn hv hb hs hex mem hd
  have total := vertex_sum D V hn hv hb hs hex mem hd range
  obtain ⟨out,reach⟩ := outside_connected D V hn hv hb hs hex mem hd none (by
    rintro (_|j) ne
    · exact (ne rfl).elim
    exact (hp j).1)
  have face (j : K) : curvatureSum D (some j) = 2 * π :=
    bounded D V hn hv hb hs hex mem _ (hp j).1
  have u : (∑ p : ↥V, (degree D p.val - 2)) + 2 = 2 * Fintype.card K := by
    rw [Fintype.sum_option,out] at total
    simp_rw [face] at total
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
    have e : (((∑ p : ↥V, (degree D p.val - 2) : ℕ) : ℝ) + 2) = 2 * (Fintype.card K : ℝ) := by
      apply mul_right_cancel₀ Real.pi_pos.ne'
      linarith only [total]
    exact_mod_cast e
  have count (h : Fintype.card K = 3) := kernel_count D V range h u
  exact ⟨⟨n,v,s,D,V,hn,hv,hb,hs,hex,mem,range,rot,count,reach⟩,u⟩

end
end PolygonDissection.Research.RowGraph.Secant
end

section
-- Source: PolygonDissection/Research/RowGraph/ExposedSide.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.RadialSectors

/-! # Exactly the adjacent chords are exposed

On a supporting line the disk inequality becomes t(1-t) ≥ 0.
Equality recovers the two endpoints, including for arbitrarily
short sides.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}

open Filter Topology

theorem outside {p q : Plane} {X : Set Plane} (hp : p ∈ interior X) :
    ∃ t : ℝ, 0 < t ∧ (1+t) • p + (-t) • q ∈ X := by
  let f (t : ℝ) := (1+t) • p + (-t) • q
  have cont : Continuous f := by unfold f; fun_prop
  have h0 : X ∈ nhds (f 0) := by simpa [f] using mem_interior_iff_mem_nhds.mp hp
  have h : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), f t ∈ X :=
    (cont.continuousAt.eventually_mem h0).filter_mono nhdsWithin_le_nhds
  have k : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), (0:ℝ) < t := self_mem_nhdsWithin
  exact (k.and h).exists

theorem frontier_iff (ha : a ≠ 0) (h : 3 ≤ n) (p : Plane) :
    p ∈ frontier (polygon c a n) ↔
      p ∈ polygon c a n ∧ ∃ i : Fin n, wall c a i p = 1 := by
  rw [frontier,(compact ..).isClosed.closure_eq,Set.mem_diff]
  apply and_congr_right
  intro hp
  constructor
  · contrapose!
    intro no
    exact inside ha h fun i => lt_of_le_of_ne (wall_le ha h i hp) (no i)
  rintro ⟨i,eq⟩ inn
  obtain ⟨t,pos,mem⟩ := outside (q := pt c) inn
  have lt := wall_le ha h i mem
  rw [wall_affine _ _ _ _ _ (by ring : (1+t)+(-t) = 1),eq,
    show wall c a i (pt c) = 0 by simp [wall,normal,frame]] at lt
  linarith

theorem chord_norm {u : ℂ} (hu : ‖u‖ = 1) (t : ℝ) :
    ‖(↑(1-t):ℂ) + (t:ℂ)*u‖ ^ 2 = 1 - 2*(1-u.re)*(t*(1-t)) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im]
  linear_combination t^2 * unit_sum hu

theorem line_disk {u z : ℂ} (hu : ‖u‖ = 1) (hs : 0 < u.im)
    (hz : ‖z‖ ≤ 1) (line : normal u z = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (↑(1-t):ℂ) + (t:ℂ)*u ∧
      (‖z‖ = 1 → t = 0 ∨ t = 1) := by
  let t := z.im / u.im
  obtain ⟨p,q⟩ := expand (z := z) hs
  rw [line,← eq_sub_iff_add_eq] at q
  rw [q] at p
  have norm : ‖z‖ ^ 2 = 1 - 2*(1-u.re)*(t*(1-t)) :=
    (congrArg (fun v => ‖v‖^2) p).trans (chord_norm hu t)
  have pos : 0 < 2*(1-u.re) := mul_pos two_pos (sub_pos.mpr (unit_re_lt hu hs))
  have le : 0 ≤ t*(1-t) := by
    apply nonneg_of_mul_nonneg_right _ pos
    nlinarith [norm_nonneg z]
  refine ⟨t,by nlinarith [sq_nonneg t],by nlinarith [sq_nonneg (1-t)],p,?_⟩
  intro e
  have eq : t*(1-t) = 0 := by
    apply mul_left_cancel₀ pos.ne'
    rw [e] at norm
    linarith
  exact (mul_eq_zero.mp eq).imp_right (fun a => (sub_eq_zero.mp a).symm)

theorem on_wall (ha : a ≠ 0) (h : 3 ≤ n) {p : Plane}
    (i : Fin n) (hp : p ∈ polygon c a n) (eq : wall c a i p = 1) :
    p ∈ edge (vertex c a n) i ∧
      (‖frame c a i p‖ = 1 → p = vertex c a n i ∨ p = vertex c a n (ProblemStatement.next i)) := by
  obtain ⟨t,lo,hi,w,endpt⟩ := line_disk (rot_norm _) (step_pos h) (norm_le ha i hp) eq
  have z := radial_triangle ha i w
  rw [sub_add_cancel,sub_self,zero_smul,add_zero] at z
  refine ⟨⟨1-t,t,sub_nonneg.mpr hi,lo,sub_add_cancel ..,z.symm⟩,?_⟩
  intro hn
  rcases endpt hn with rfl|rfl <;> simp [z]

theorem edge_wall (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) {p : Plane}
    (hp : p ∈ edge (vertex c a n) i) :
    p ∈ polygon c a n ∧ wall c a i p = 1 := by
  obtain ⟨x,y,hx,hy,sum,rfl⟩ := hp
  refine ⟨convex c a n (vertex_mem c a i) (vertex_mem c a _) hx hy sum,?_⟩
  rw [wall_affine c a i _ _ sum,wall_first ha,wall_second ha h,mul_one,mul_one,sum]

theorem frontier_eq (c : ℂ) (ha : a ≠ 0) (h : 3 ≤ n) :
    frontier (polygon c a n) = ⋃ i, edge (vertex c a n) i := by
  ext x
  rw [frontier_iff ha h,Set.mem_iUnion]
  constructor
  · rintro ⟨hp,i,eq⟩
    exact ⟨i,(on_wall ha h i hp eq).1⟩
  rintro ⟨i,hi⟩
  have e := edge_wall ha h _ hi
  exact ⟨e.1,i,e.2⟩

theorem vertex_on_wall (ha : a ≠ 0) (h : 3 ≤ n) {i j : Fin n}
    (eq : wall c a i (vertex c a n j) = 1) :
    j = i ∨ j = ProblemStatement.next i :=
  ((on_wall ha h i (vertex_mem c a j) eq).2 (frame_unit ha c i j)).imp
    (fun e => vertex_injective ha c n e) (fun e => vertex_injective ha c n e)

theorem both_on_wall (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) {p q : Plane}
    (hp : p ∈ polygon c a n) (hq : q ∈ polygon c a n)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (sum : x + y = 1)
    (sat : wall c a i (x • p + y • q) = 1) : wall c a i p = 1 ∧ wall c a i q = 1 := by
  rw [wall_affine _ _ _ _ _ sum] at sat
  have bp := wall_le ha h i hp
  have bq := wall_le ha h i hq
  constructor
  · exact bp.antisymm (le_of_mul_le_mul_left (by nlinarith only [sat,sum,hy,bq]) hx)
  exact bq.antisymm (le_of_mul_le_mul_left (by nlinarith only [sat,sum,hx,bp]) hy)

theorem common_endpoint (ha : a ≠ 0) (h : 3 ≤ n) {i j : Fin n} (ne : i ≠ j)
    {p : Plane} (hi : p ∈ edge (vertex c a n) i) (hj : p ∈ edge (vertex c a n) j) :
    p = vertex c a n i ∨ p = vertex c a n (ProblemStatement.next i) := by
  obtain ⟨x,y,hx,hy,sum,rfl⟩ := hi
  rcases hx.eq_or_lt with e|pos
  · rw [← e,zero_add] at sum
    exact .inr (by rw [← e,sum,zero_smul,one_smul,zero_add])
  rcases hy.eq_or_lt with e|pos'
  · rw [← e,add_zero] at sum
    exact .inl (by rw [← e,sum,zero_smul,one_smul,add_zero])
  have both := both_on_wall ha h j (vertex_mem c a i) (vertex_mem c a _) pos pos' sum
    (edge_wall ha h _ hj).2
  have e := (vertex_on_wall ha h both.1).resolve_left ne
  have f := (vertex_on_wall ha h both.2).resolve_right
    (by rw [← e]; exact SimplePolygonLocal.next_ne_self h i)
  exact (next_next h j ((congrArg ProblemStatement.next e.symm).trans f)).elim

theorem simple (c : ℂ) (ha : a ≠ 0) (h : 3 ≤ n) : SimplePolygon (polygon c a n) :=
  ⟨compact c a n,⟨_,center_inside c ha h⟩,n,h,vertex c a n,vertex_injective ha c n,
    frontier_eq c ha h,fun _ _ ne _ hx =>
      ⟨common_endpoint ha h ne hx.1 hx.2,common_endpoint ha h ne.symm hx.2 hx.1⟩⟩

end
end PolygonDissection.Research.RowGraph.RegularHull
end

section
-- Source: PolygonDissection/Research/Filling/Partition.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import Mathlib.Analysis.Convex.Measure
-- import hoisted: import PolygonDissection.Research.Filling.Frontier
-- import hoisted: import PolygonDissection.InteriorScopeNormalization
-- import hoisted: import PolygonDissection.ProblemArea

/-! # Partitions by regular closed cores -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

/-- The data recovered on one shore after removing zero-width appendages. -/
structure Partition {n : ℕ} (H : Set Plane) (P : Fin n → Set Plane) : Prop where
  compact : IsCompact H
  exterior : IsConnected Hᶜ
  regular : core H = H
  piece : ∀ i, IsCompact (P i)
  reg : ∀ i, core (P i) = P i
  conn : ∀ i, IsConnected (interior (P i))
  poly : ∀ i, PolygonalBoundary (P i)
  cover : (⋃ i, P i) = H
  dis : Pairwise (fun i j => Disjoint (interior (P i)) (P j))

variable {n : ℕ} {P Q : Fin n → Set Plane} {i j k : Fin n}

theorem core_partition (s : SimplePolygon H)
    (p : ∀ i, InteriorConnectedPolygon (P i)) (c : (⋃ i, P i) = H)
    (d : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    Partition H (fun i => core (P i)) := by
  have r : core H = H := RowGraph.Secant.simple_regular H s
  have cl (i) := (p i).1.1.isClosed
  exact ⟨s.1,outside s,r,
    fun i => (p i).1.1.of_isClosed_subset isClosed_closure (core_subset (cl i)),
    fun i => congrArg closure (core_interior (cl i)),
    fun i => by rw [core_interior (cl i)];exact (p i).2,
    fun i => (of_boundary (p i).1.2.2.2).polygonal_core,
    core_cover P cl r c,fun i j h => by
      change Disjoint (interior (core (P i))) (core (P j))
      rw [core_interior (cl i)]
      exact (d h).closure_right isOpen_interior⟩

theorem both_partitions (s : SimplePolygon H) (t : SimplePolygon G)
    (d : CommonDissection InteriorConnectedPolygon H G n) :
    ∃ (P : Fin n → Set Plane) (f : Fin n → RigidMotion),
    Partition H P ∧ Partition G (fun i => (f i).toEquiv '' P i) := by
  obtain ⟨A,f,p,c,l,d,b⟩ := d
  refine ⟨_,f,core_partition s p c d,?_⟩
  simp_rw [image_core]
  exact core_partition t (fun i => image_interiorConnectedPolygon (p i)
    (f i).toEquiv one_ne_zero fun x y => by simpa using (f i).preserves x y) l b

open MeasureTheory ProblemArea

theorem SegmentCover.null (poly : SegmentCover A) : volume A = 0 := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  obtain ⟨n,a,b,eq⟩ := poly
  apply measure_mono_null eq
  apply measure_iUnion_null
  intro i
  obtain ⟨l,onto,line⟩ := line_coord (a i) (b i)
  refine measure_mono_null ?_ ((convex_segment (a i) (b i) : Convex ℝ _).addHaar_frontier volume)
  intro z hz
  refine ⟨subset_closure hz,fun h => ?_⟩
  have dense : Dense (l ⁻¹' ({l (a i)} : Set ℝ)ᶜ) :=
    (dense_compl_singleton _).preimage (l.isOpenMap onto)
  obtain ⟨x,hx,u⟩ := dense.inter_open_nonempty _ isOpen_interior ⟨z,h⟩
  exact u (line _ (interior_subset hx))

/-- The measure identity needs no restrictions on the incidence graph,
interior connectivity or shared boundaries. -/
theorem area_partition (poly : ∀ i, PolygonalBoundary (P i)) (c : (⋃ i, P i) = H)
    (d : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    area H = ∑' i, area (P i) := by
  unfold area
  rw [planeVolume_eq_volume,← c]
  refine le_antisymm (measure_iUnion_le _) ?_
  calc
    _ = ∑' i, volume (interior (P i)) := tsum_congr fun i =>
      (measure_interior_of_null_frontier (of_boundary (poly i)).null).symm
    _ = volume (⋃ i, interior (P i)) := (measure_iUnion d
      (fun _ => isOpen_interior.measurableSet)).symm
    _ ≤ _ := measure_mono (iUnion_mono fun _ => interior_subset)

theorem closed_full_area (c : IsCompact F) (reg : core H = H)
    (sub : F ⊆ H) (eq : area F = area H) : F = H := by
  apply Subset.antisymm sub
  suffices h : interior H ⊆ F by
    exact reg.symm.subset.trans (closure_minimal h c.isClosed)
  intro z hz
  by_contra h
  have pos := (isOpen_interior.inter c.isClosed.isOpen_compl).measure_pos volume
    (show (interior H ∩ Fᶜ).Nonempty from ⟨z,hz,h⟩)
  unfold area at eq
  rw [planeVolume_eq_volume] at eq
  have zero : volume (H \ F) = 0 := by
    rw [measure_diff sub c.measurableSet.nullMeasurableSet c.measure_lt_top.ne,eq,tsub_self]
  exact pos.ne' (measure_mono_null (inter_subset_inter_left Fᶜ interior_subset) zero)

namespace Partition

variable (d : Partition H P)
include d

theorem sub (i : Fin n) : P i ⊆ H := d.cover ▸ subset_iUnion P i

theorem fills (i : Fin n) : ∃ F, Envelope (P i) F :=
  (exists_envelope (d.piece i).isClosed d.compact d.exterior (d.sub i)).imp
    fun _ h => h.1

theorem simple (e : Envelope (P i) F) : SimplePolygon F :=
  e.simple (d.reg i) (d.conn i) (of_boundary (d.poly i))

theorem total : area H = ∑' i, area (P i) :=
  area_partition d.poly d.cover (fun _ _ h => (d.dis h).mono_right interior_subset)

theorem equal_area {f : Fin n → RigidMotion} (b : Partition G (fun i => (f i).toEquiv '' P i)) :
    area H = area G := by
  rw [d.total,b.total]
  exact tsum_congr fun i => (area_rigid_image (f i) (P i)).symm

theorem contained (e : Envelope (P i) F) : F ⊆ H :=
  e.minimal d.compact d.exterior (d.sub i)

theorem full_iff (e : Envelope (P i) F) : F = H ↔ area F = area H :=
  ⟨fun h => congrArg _ h,closed_full_area e.compact d.regular (d.contained e)⟩

end Partition

end
end PolygonDissection.Research.Filling
end

section
-- Source: PolygonDissection/Research/RowGraph/Actual.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.PairPeriod
-- import hoisted: import PolygonDissection.Research.RowGraph.Matching
-- import hoisted: import PolygonDissection.LeafActualPairing
-- import hoisted: import PolygonDissection.LeafRealPieces
-- import hoisted: import PolygonDissection.Research.RowGraph.AngularEuler

/-! # Paired occurrences supplied by actual true-edge systems

First pair any given indexing of the free edges, retaining both endpoint
witnesses. Number the resulting two-cycles only when requested. -/
namespace PolygonDissection.Research.RowGraph
open ProblemStatement LeafActualCongruence LeafPairTransport LeafSlotPairing
open scoped Classical
noncomputable section

/-- Follow the same base path at both endpoints. No assumption on
fixed points, finiteness or even involutivity is needed for the lift. -/
theorem lift_both {X : Type*} {C I : X → X} (r s : X → Bool) {x y}
    (path : Reach C I x y) :
    ∃ t, ∀ b, Reach (lift C r) (lift I s) (x,b) (y,xor b t) := by
  induction path with
  | refl => exact ⟨false,fun b => by simp only [Bool.xor_false]; exact .refl⟩
  | @tail u v _ e ih =>
    obtain ⟨t,h⟩ := ih
    rcases e with rfl|rfl
    · exact ⟨xor t (r u),fun b => (h b).tail (.inl (by rw [← Bool.xor_assoc]; rfl))⟩
    · exact ⟨xor t (s u),fun b => (h b).tail (.inr (by rw [← Bool.xor_assoc]; rfl))⟩

universe u v
section Systems
variable {K : Type*} {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] {P Q : K → Set Plane}
variable (S : EdgeSystem P X) (T : EdgeSystem Q Y)
local notation "p" => LeafActualPairing.p S T
local notation "q" => LeafActualPairing.q S T
local notation "J" => LeafActualPairing.I S T

open LeafTrueEdges LeafGeometricPairing

omit [Fintype X] [Fintype Y] in
/-- The pairing of the given free edges, before any numbering into
two-cycles. Both flags of each edge travel along a common path. -/
theorem pair_free_edges [Finite X] [Finite Y] {A : Type*} (g : A ≃ Leaf J)
    (hu : ∀ a b c, opposite p q placement a b → opposite p q placement a c → b = c)
    (f : K → RigidMotion) (hf : ∀ i, (f i).toEquiv '' P i = Q i) :
    ∃ (m : A → A) (r : A → Bool), Function.Involutive m ∧ (∀ x, m x ≠ x) ∧
      (∀ x, r (m x) = r x) ∧
      (∀ x, sqDist (p (g (m x)).val) (q (g (m x)).val) = sqDist (p (g x).val) (q (g x).val)) ∧
      ∀ x b, Reach (lift (LeafActualPairing.C S T f hf) (LeafActualPairing.revC S T f hf))
        (lift J (exactReverse J)) ((g x).val,b) ((g (m x)).val,xor b (r x)) := by
  let C := LeafActualPairing.C S T f hf
  let v := LeafActualPairing.revC S T f hf
  have c : Function.Involutive C := across_involutive _
  have i : Function.Involutive J := overlap_involutive _ _ _ hu
  have other := PairPeriod.finite _ _ c i (across_free _)
  let m x := g.symm (partner C J other (g x))
  have mate (x) : g (m x) = partner C J other (g x) := g.apply_symm_apply _
  have inv : Function.Involutive m := fun x => g.injective (by
    rw [mate,mate,partner_involutive _ _ c i other])
  have ne (x) : m x ≠ x := fun h =>
    (partner_spec C J other (g x)).1 ((mate x).symm.trans (congrArg g h))
  have path (x) : Reach C J (g x).val (g (m x)).val := by
    rw [mate]; exact (partner_spec _ _ other _).2
  choose r runs using fun x => lift_both v (exactReverse J) (path x)
  refine ⟨m,r,inv,ne,?_,fun x => reach_invariant C J (fun a => sqDist (p a) (q a))
    (across_length _ S.p S.q T.p T.q (congrEquiv_length _ _ _ hf))
    (overlap_length _ _ _ hu) (path x),runs⟩
  -- The induced slot matching squares to the identity. Reading
  -- its second coordinate gives symmetry of the reversal bit.
  have a := lift_involutive C v c (across_reverse _ _)
  have b := lift_involutive J (exactReverse J) i (exactReverse_invariant _ i)
  have u := PairPeriod.finite _ _ a b
    (fun d e => across_free _ d.1 (congrArg Prod.fst e))
  let slot (x : A) (t : Bool) : Leaf (lift J (exactReverse J)) :=
    ⟨((g x).val,t),(exactLift_fixed _ _).mpr (g x).property⟩
  have ends (x t) : partner _ _ u (slot x t) = slot (m x) (xor t (r x)) :=
    partner_eq _ _ u _ _ (fun h => ne x (g.injective (Subtype.ext
      (congrArg Prod.fst (congrArg Subtype.val h))))) (runs x t)
  intro x
  have eq := partner_involutive _ _ a b u (slot x false)
  rw [ends x false,ends] at eq
  have h : xor (xor false (r x)) (r (m x)) = false := congrArg Prod.snd (congrArg Subtype.val eq)
  rw [Bool.false_xor] at h
  exact Bool.xor_right_inj.mp (h.trans (Bool.xor_self _).symm)

omit [Fintype X] [Fintype Y] in
theorem free_positive (x : Leaf J) : 0 < sqDist (p x.val) (q x.val) := by
  have ne : p x.val ≠ q x.val := by
    cases x.val with
    | inl a => exact (S.edge a).1
    | inr b => exact (T.edge b).1
  unfold sqDist
  have h : (p x.val).1 - (q x.val).1 ≠ 0 ∨ (p x.val).2 - (q x.val).2 ≠ 0 := by
    by_contra! h
    exact ne (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
  rcases h with h|h <;> nlinarith [sq_pos_of_ne_zero h,
    sq_nonneg ((p x.val).1 - (q x.val).1),sq_nonneg ((p x.val).2 - (q x.val).2)]

/-- Both endpoints of each pair are transported through the existing
alternating reach relation with the same reversal bit. No bound on the
number of owners or vertices is used. -/
theorem actual_occurrences (V W : Finset Plane)
    (hP : ∀ i, IsClosed (P i)) (hQ : ∀ i, IsClosed (Q i))
    (hp : ∀ z ∉ V, ∀ i j k, i ≠ j → z ∈ P i → z ∈ P j → z ∈ P k → k = i ∨ k = j)
    (hq : ∀ z ∉ W, ∀ i j k, i ≠ j → z ∈ Q i → z ∈ Q j → z ∈ Q k → k = i ∨ k = j)
    (f : K → RigidMotion) (hf : ∀ i, (f i).toEquiv '' P i = Q i) :
    ∃ E : Type (max u v), Finite E ∧ ∃ (g : Occ E ≃ Leaf J) (L : E → ℝ) (rev : E → Bool),
      (∀ e, 0 < L e) ∧
      (∀ i, Real.sqrt (sqDist (p (g i).val) (q (g i).val)) = L i.1) ∧
      (∀ i b, Reach
        (lift (LeafActualPairing.C S T f hf) (LeafActualPairing.revC S T f hf))
        (lift J (exactReverse J)) ((g i).val,b)
        ((g (mate i)).val,xor b (rev i.1))) := by
  obtain ⟨m,r,inv,free,matchRev,length,both⟩ :=
    pair_free_edges S T (Equiv.refl _)
      (LeafActualPairing.combined_opposite_unique S T V W hP hQ hp hq) f hf
  simp only [Equiv.refl_apply] at length both
  obtain ⟨E,fin,g,flip⟩ := enumerate m inv free
  refine ⟨E,fin,g,(fun e => Real.sqrt (sqDist (p (g (e,false)).val) (q (g (e,false)).val))),
    (fun e => r (g (e,false))),fun e => Real.sqrt_pos.mpr (free_positive S T _),?_,?_⟩
  · rintro ⟨e,b⟩
    cases b
    · rfl
    · change Real.sqrt (sqDist (p (g (mate (e,false))).val) (q (g (mate (e,false))).val)) = _
      rw [flip,length]
  · intro i b
    rw [flip]
    have bit : r (g (i.1,false)) = r (g i) := by
      rcases i with ⟨e,s⟩
      cases s
      · rfl
      · change r (g (e,false)) = r (g (mate (e,false)))
        rw [flip,matchRev]
    simpa only [bit] using both (g i) b

end Systems

open LeafRealPieces
variable {K : Type u} [Fintype K] {P Q : K → Set Plane}

/-- Extract a finite true-edge system and the finite exceptional set
from the same subdivision used for the angular Euler formula. -/
theorem subdivision (X : Set Plane) (hX : SimplePolygon X)
    (hp : ∀ i, SimplePolygon (P i)) (cov : (⋃ i, P i) = X)
    (dis : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))) :
    (∃ T : Type u, Finite T ∧ Nonempty (EdgeSystem P T)) ∧
    ∃ V : Finset Plane, ∀ z ∉ V, ∀ i j k, i ≠ j → z ∈ P i → z ∈ P j → z ∈ P k → k = i ∨ k = j := by
  obtain ⟨w,_⟩ := Secant.dissection X P hX hp cov dis
  obtain ⟨hc,hr,_,hd⟩ := Secant.exterior_cover X P hX.1.isClosed
    (Secant.simple_regular _ hX) (fun i => (hp i).1.isClosed)
    (fun i => Secant.simple_regular _ (hp i)) cov dis
  refine ⟨⟨RealEdges w.edges Option.some,inferInstance,⟨piecesOnly w.edges⟩⟩,w.vertices,?_⟩
  intro z hz i j k ne hi hj hk
  exact (Secant.at_most_two w.size w.distinct w.boundary w.intersections w.vertex_mem hc hr hd
    z hz (some i) (some j) (some k) (fun eq => ne (Option.some.inj eq)) hi hj hk).imp
    Option.some.inj Option.some.inj

/-- A theorem about actual polygonal covers, before the construction
of rows. Both carriers, both enumerations and all endpoint witnesses
are outputs. The number of pieces is unrestricted. -/
theorem dissection_occurrences (X Y : Set Plane) (hX : SimplePolygon X) (hY : SimplePolygon Y)
    (hp : ∀ i, SimplePolygon (P i)) (hq : ∀ i, SimplePolygon (Q i))
    (covP : (⋃ i, P i) = X) (covQ : (⋃ i, Q i) = Y)
    (disP : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j)))
    (disQ : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j)))
    (f : K → RigidMotion) (hf : ∀ i, (f i).toEquiv '' P i = Q i) :
    ∃ U V : Type u, Finite U ∧ Finite V ∧ ∃ (S : EdgeSystem P U) (T : EdgeSystem Q V),
    ∃ E : Type u, Finite E ∧
    ∃ (g : Occ E ≃ Leaf (LeafActualPairing.I S T)) (L : E → ℝ) (rev : E → Bool),
      (∀ e, 0 < L e) ∧
      (∀ i, Real.sqrt (sqDist (LeafActualPairing.p S T (g i).val)
        (LeafActualPairing.q S T (g i).val)) = L i.1) ∧
      (∀ i b, Reach
        (lift (LeafActualPairing.C S T f hf) (LeafActualPairing.revC S T f hf))
        (lift (LeafActualPairing.I S T) (exactReverse (LeafActualPairing.I S T))) ((g i).val,b)
        ((g (mate i)).val,xor b (rev i.1))) := by
  obtain ⟨⟨U,fu,⟨S⟩⟩,M,hm⟩ := subdivision X hX hp covP disP
  obtain ⟨⟨V,fv,⟨T⟩⟩,N,hn⟩ := subdivision Y hY hq covQ disQ
  letI := Fintype.ofFinite U
  letI := Fintype.ofFinite V
  exact ⟨U,V,fu,fv,S,T,actual_occurrences S T M N (fun i => (hp i).1.isClosed)
    (fun i => (hq i).1.isClosed) hm hn f hf⟩

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/RowGraph/CircularTurn.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.ExposedSide

/-! # Intrinsic turns of the cyclic vertex sequence

The directed chord rotates by the common step. The local nonzero
determinant rules out local straightness at every listed vertex.
-/
namespace PolygonDissection.Research.RowGraph.RegularHull
open ProblemStatement Aligned Conjugates
open scoped Classical BigOperators ComplexConjugate Real
noncomputable section

variable {n : ℕ} {c a : ℂ}

open EndpointGeometry LeafRigidCorners LeafTrueEdges DirectedAngle

theorem step_range (h : 3 ≤ n) : 0 < 2 / (n:ℝ) * π ∧ 2 / (n:ℝ) * π < π := by
  have t : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  exact ⟨by positivity,mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one (by positivity)).mpr t)⟩

theorem arg_step (h : 3 ≤ n) : (step n).arg = 2 / (n:ℝ) * π := by
  obtain ⟨lo,hi⟩ := step_range h
  rw [step,rot,Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self _).mpr ⟨by linarith,by linarith⟩

theorem gap (h : 3 ≤ n) {d : ℂ} (hd : d ≠ 0) :
    turn (step n * d) (-d) = π - 2 / (n:ℝ) * π := by
  obtain ⟨lo,hi⟩ := step_range h
  apply eq_of_phase (turn_range _ _) ⟨by linarith,by linarith⟩
  have hs : step n ≠ 0 := norm_ne_zero_iff.mp (by rw [step,rot_norm]; norm_num)
  rw [turn_coe,Complex.arg_mul_coe_angle hs hd,Complex.arg_neg_coe_angle hd,
    arg_step h,Real.Angle.coe_sub]
  abel

variable (c a)

def chord (i : Fin n) := vector (vertex c a n i) (vertex c a n (ProblemStatement.next i))

theorem chord_eq (i : Fin n) : chord c a i = radial a i * (step n - 1) := by
  rw [chord,vector_diff,vertex,vertex,coord_pt,coord_pt,radial_next]
  ring

theorem chord_step (i : Fin n) :
    chord c a (ProblemStatement.next i) = step n * chord c a i := by
  rw [chord_eq,chord_eq,radial_next]
  ring

theorem chord_norm_eq (i : Fin n) : ‖chord c a i‖ = sideLength a n := by
  rw [chord_eq,norm_mul,radial_norm,sideLength]

theorem back (i : Fin n) :
    vector (vertex c a n (ProblemStatement.next i)) (vertex c a n i) = -chord c a i := by
  rw [chord,vector_diff,vector_diff,neg_sub]

variable {a}

theorem chord_ne (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) : chord c a i ≠ 0 := by
  rw [← norm_pos_iff,chord_norm_eq]
  exact side_pos ha h

theorem turn_next (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) :
    turn (chord c a (ProblemStatement.next i)) (-chord c a i) =
      π - 2 / (n:ℝ) * π := by
  rw [chord_step]
  exact gap h (chord_ne c ha h i)

theorem turn_prev (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) :
    turn (-chord c a i) (chord c a (ProblemStatement.next i)) =
      π + 2 / (n:ℝ) * π := by
  have e := turn_next c ha h i
  have ne : (chord c a (ProblemStatement.next i)).arg ≠ (-chord c a i).arg :=
    mt (turn_zero_iff _ _).mpr (by rw [e]; linarith [(step_range h).2])
  linarith [CellAngleAccounting.turn_complement _ _ ne]

theorem det_ne (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) :
    let u := chord c a (ProblemStatement.next i)
    let v := -chord c a i
    u.re * v.im - u.im * v.re ≠ 0 := by
  try dsimp only
  rw [← turn_det,turn_next c ha h,Real.sin_pi_sub]
  exact mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr (chord_ne c ha h _))
    (norm_ne_zero_iff.mpr (neg_ne_zero.mpr (chord_ne c ha h _))))
    (Real.sin_pos_of_pos_of_lt_pi (step_range h).1 (step_range h).2).ne'

theorem side (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) :
    segment ℝ (vertex c a n i) (vertex c a n (ProblemStatement.next i)) ⊆
      frontier (polygon c a n) := by
  rw [frontier_eq c ha h]
  exact Set.subset_iUnion (edge (vertex c a n)) i

theorem corner_next (ha : a ≠ 0) (h : 3 ≤ n) (j : Fin n) :
    trueCorner (polygon c a n) (vertex c a n (ProblemStatement.next j)) := by
  let p := vertex c a n (ProblemStatement.next j)
  let q := vertex c a n (ProblemStatement.next (ProblemStatement.next j))
  let r := vertex c a n j
  have left : LocalPolygonGeometry.edgeSet p q ⊆ frontier (polygon c a n) := by
    rw [SimplePolygonLocal.edgeSet_eq_segment]
    exact side c ha h _
  have right : LocalPolygonGeometry.edgeSet p r ⊆ frontier (polygon c a n) := by
    rw [SimplePolygonLocal.edgeSet_eq_segment,segment_symm]
    exact side c ha h j
  refine ⟨side c ha h j (right_mem_segment ..),?_⟩
  rintro ⟨U,hU,hpU,d,e,_,⟨t,_,_,hp⟩,hlocal⟩
  rw [LeafRawBridge.mix_eq_edgePoint] at hp
  obtain ⟨k,hx,hy⟩ := LeafStraightRuns.ray_on_local_line _ p q d e U hU hpU t hp hlocal left
  obtain ⟨l,hr,hs⟩ := LeafStraightRuns.ray_on_local_line _ p r d e U hU hpU t hp hlocal right
  apply det_ne c ha h j
  rw [← back]
  change (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1) = 0
  rw [hx,hy,hr,hs]
  ring

theorem corner (ha : a ≠ 0) (h : 3 ≤ n) (i : Fin n) :
    trueCorner (polygon c a n) (vertex c a n i) := by
  obtain ⟨j,e⟩ := (finRotate n).surjective i
  rw [SimplePolygonLocal.rotate_eq_next] at e
  rw [← e]
  exact corner_next c ha h j

theorem listed (ha : a ≠ 0) (h : 3 ≤ n) {p : Plane} (hp : trueCorner (polygon c a n) p) :
    ∃ i, vertex c a n i = p :=
  LeafRawBridge.trueCorner_is_raw_vertex _ _ h (vertex_injective ha c n) (frontier_eq c ha h)
    (fun _ _ ne _ hx => ⟨common_endpoint ha h ne hx.1 hx.2,
      common_endpoint ha h ne.symm hx.2 hx.1⟩) p hp

def cornerEquiv (ha : a ≠ 0) (h : 3 ≤ n) :
    Fin n ≃ {p // trueCorner (polygon c a n) p} :=
  Equiv.ofBijective (fun i => ⟨_,corner c ha h i⟩)
    ⟨fun _ _ e => vertex_injective ha c n (congrArg Subtype.val e),by
      rintro ⟨p,hp⟩
      obtain ⟨i,rfl⟩ := listed c ha h hp
      exact ⟨i,rfl⟩⟩

theorem count (ha : a ≠ 0) (h : 3 ≤ n) :
    Nat.card {p // trueCorner (polygon c a n) p} = n := by
  rw [← Nat.card_congr (cornerEquiv c ha h),Nat.card_eq_fintype_card,Fintype.card_fin]

end
end PolygonDissection.Research.RowGraph.RegularHull
end

section
-- Source: PolygonDissection/Research/RowGraph/ConvexHost.lean
-- import hoisted: import PolygonDissection.Research.RowGraph.Axis
-- import hoisted: import PolygonDissection.Research.RowGraph.AngularEuler
-- import hoisted: import PolygonDissection.Research.EndpointGeometry.BoundaryMarks

/-! # The exterior of an arbitrary convex polygonal tiling

Convexity turns the directed left germ of every exterior raw
cell into a supporting half-plane. This supplies the strict
exterior-angle condition at every intrinsic corner.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

/-- The original geometric inputs on one shore. -/
structure Tiling {K : Type*} (H : Set Plane) (P : K → Set Plane) : Prop where
  host : SimplePolygon H
  convex : Convex ℝ H
  pieces : ∀ i, SimplePolygon (P i)
  cover : (⋃ i, P i) = H
  disjoint : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))

/-- A left-facing exterior germ on a convex body determines
a global right support. -/
theorem right_support {H : Set Plane} (host : SimplePolygon H) (conv : Convex ℝ H)
    {a b : Plane} (ha : a ∈ H) (hb : b ∈ H)
    (side : SideAt ((interior H)ᶜ) a b (edgePoint a b (1/2)) true)
    (z : Plane) (hz : z ∈ H) : signedLine a b z ≤ 0 := by
  obtain ⟨U,op,mid,s⟩ := side
  let m := edgePoint a b (1/2)
  have hm : m ∈ H := conv.segment_subset ha hb (by
    rw [← SimplePolygonLocal.edgeSet_eq_segment]
    exact ⟨1/2,⟨by norm_num,by norm_num⟩,rfl⟩)
  obtain ⟨t,lo,hi,u⟩ := LeafStraightRuns.short_ray m z U op mid
  have inH : edgePoint m z t ∈ H := conv.segment_subset hm hz (by
    rw [← SimplePolygonLocal.edgeSet_eq_segment]
    exact ⟨t,⟨lo.le,hi.le⟩,rfl⟩)
  have edge : signedLine a b (edgePoint m z t) = t * signedLine a b z := by
    unfold signedLine
    dsimp only [m,edgePoint,AffineSectorTransport.det]
    ring
  by_contra! bad
  have inside := (s (edgePoint m z t) u).mpr (by rw [edge]; exact mul_pos lo bad)
  rw [(exterior_data H host.1.isClosed (Secant.simple_regular _ host)).1]
    at inside
  exact inside inH

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

include B

theorem raw : Nonempty (Raw (withExterior H P)) :=
  ⟨(Secant.dissection H P B.host B.pieces B.cover B.disjoint).choose⟩

omit [Fintype K] in
theorem closed : ∀ i, IsClosed (withExterior H P i)
  | none => isOpen_interior.isClosed_compl
  | some j => (B.pieces j).1.isClosed

omit [Fintype K] in
theorem regular : ∀ i, closure (interior (withExterior H P i)) = withExterior H P i
  | none => (exterior_data H B.host.1.isClosed (Secant.simple_regular _ B.host)).2.1
  | some j => Secant.simple_regular _ (B.pieces j)

omit [Fintype K] in
theorem apart : Pairwise fun i j =>
    Disjoint (interior (withExterior H P i)) (interior (withExterior H P j)) :=
  (Secant.exterior_cover H P B.host.1.isClosed (Secant.simple_regular _ B.host)
    (fun j => (B.pieces j).1.isClosed) (fun j => Secant.simple_regular _ (B.pieces j))
    B.cover B.disjoint).2.2.2

/-- Two distinct closed pieces at a nonvertex exhaust the owners,
including the exterior. -/
theorem two_owners (x : Plane) (miss : x ∉ w.vertices) :
    ∀ i j k, i ≠ j → x ∈ withExterior H P i → x ∈ withExterior H P j →
      x ∈ withExterior H P k → k = i ∨ k = j :=
  Secant.at_most_two w.size w.distinct w.boundary w.intersections w.vertex_mem
    B.closed B.regular B.apart x miss

theorem rays : RayUnique w := fun p =>
  Secant.ray_injective D w.vertices w.size w.distinct w.boundary
    w.intersections w.exactParams w.vertex_mem B.apart p

theorem positive (p) (d : Fiber D p) : 0 < sectorAngle D p d :=
  sector_pos D p (B.rays w p) d

theorem exterior_mem (d : O) (ext : d.1 = none) : w.data.start d ∈ H ∧ w.data.finish d ∈ H := by
  have sub := (raw_boundary_rays w.data w.vertices w.boundary w.exactParams d).1
  rw [SimplePolygonLocal.edgeSet_eq_segment,ext,Secant.outside_frontier B.host] at sub
  exact ⟨B.host.1.isClosed.frontier_subset (sub (left_mem_segment ℝ _ _)),
    B.host.1.isClosed.frontier_subset (sub (right_mem_segment ℝ _ _))⟩

theorem support (d : O) (ext : d.1 = none) (z : Plane) (hz : z ∈ H) :
    signedLine (w.data.start d) (w.data.finish d) z ≤ 0 := by
  obtain ⟨ha,hb⟩ := B.exterior_mem w d ext
  have left : SideAt (withExterior H P d.1) (w.data.start d) (w.data.finish d)
      (edgePoint (w.data.start d) (w.data.finish d) (1/2)) true := w.data.left_germ d.1 d.2
  rw [ext] at left
  exact right_support B.host B.convex ha hb left z hz

theorem exterior_angle (d : O) (ext : d.1 = none) : Real.pi ≤ rawAngle D d := by
  have pos : 0 < rawAngle D d := B.positive w _
    (⟨d,rfl⟩ : Fiber D (w.data.start d))
  have sup := B.support w d ext _ (B.exterior_mem w (w.data.phi.symm d) ext).1
  by_contra! small
  have sin := Real.sin_pos_of_pos_of_lt_pi pos small
  rw [rawAngle_turn] at sin
  have nz : w.data.start d ≠ w.data.finish d := w.data.nondegenerate d.1 d.2
  have nz' : w.data.start (w.data.phi.symm d) ≠ w.data.start d := by
    rw [← prev_finish D d]
    exact w.data.nondegenerate _ _
  have det := mul_pos (mul_pos (norm_pos_iff.mpr (displacement_ne _ _ nz))
    (norm_pos_iff.mpr (displacement_ne _ _ nz'.symm))) sin
  rw [DirectedAngle.turn_det] at det
  exact not_lt.mpr sup det

theorem exterior_reflex (d : O) (ext : d.1 = none) (trueAt : IsCorner w d) :
    Real.pi < rawAngle D d :=
  lt_of_le_of_ne (B.exterior_angle w d ext) ((LeafAngleSupply.true_iff D w.vertices w.size
    w.distinct w.boundary w.intersections w.exactParams w.vertex_mem d).mp trueAt).symm

/-- Intrinsic corners of the host, enumerated by this subdivision. -/
def corners (w : Raw (withExterior H P)) : Finset Plane :=
  w.vertices.filter (trueCorner H)

omit [Fintype K] in
theorem ext_corner {p : Plane} :
    trueCorner (withExterior H P none) p ↔ trueCorner H p := by
  unfold trueCorner locallyStraight
  rw [Secant.outside_frontier B.host]

theorem cover_corner {p : Plane} (hp : trueCorner H p) :
    ∃! d : O, d.1 = none ∧ w.data.start d = p :=
  corner_occurrence D w.vertices w.size w.distinct w.boundary w.intersections w.exactParams
    w.vertex_mem none p (B.ext_corner.mpr hp)

theorem mem_corners {p : Plane} : p ∈ corners w ↔ trueCorner H p := by
  rw [corners, Finset.mem_filter]
  refine ⟨And.right, fun hp => ⟨?_,hp⟩⟩
  obtain ⟨d,⟨_,rfl⟩,_⟩ := B.cover_corner w hp
  exact w.start_mem_vertices d

theorem profile : CornerProfile w (corners w) where
  stop d hd := by rw [EndpointGeometry.IsCorner,hd,B.ext_corner,B.mem_corners]
  cover p hp := by
    obtain ⟨d,⟨h1,h2⟩,_⟩ := B.cover_corner w ((B.mem_corners w).mp hp)
    exact ⟨d,h2,h1⟩

theorem corner_in (x : X) (hx : w.edges.owner x = none) :
    w.edges.p x ∈ corners w :=
  ((B.profile w).stop _ hx).mp x.property

theorem corner_out (x : X) (hx : w.edges.owner x = none) :
    w.edges.q x ∈ corners w := B.corner_in w (truePerm D x) ((LeafTrueRuns.nextTrue_owner D x).trans hx)

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/Filling/Atomize.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.Filling.Components
-- import hoisted: import PolygonDissection.Research.Filling.Partition

/-! # Dissecting by closures of interior components -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

open MeasureTheory

theorem SegmentCover.dense (b : SegmentCover A) : Dense Aᶜ := by
  have z : interior A = ∅ := not_nonempty_iff_eq_empty.mp fun h =>
    (isOpen_interior.measure_pos volume h).ne' (measure_mono_null interior_subset b.null)
  rw [dense_iff_closure_eq,closure_compl,z,compl_empty]

variable {ι : Type*} {P : ι → Set Plane}

/-- Both covers use the very same components, indexed before moving
any pieces. Agreement on a dense set suffices, even if the
placement is by arbitrary ambient homeomorphisms. -/
theorem atom_cover_dense [Finite ι] (s : SimplePolygon H) (f : ι → Plane ≃ₜ Plane)
    (b : ∀ i, SegmentCover (frontier (P i))) (c : Dense {x | x ∈ (⋃ i, f i '' P i) ↔ x ∈ H}) :
    (⋃ a : Atoms P, f a.1 '' closure (region a.2)) = H := by
  letI := atoms_finite b
  simp_rw [Homeomorph.image_closure]
  rw [← closure_iUnion_of_finite]
  have dense : Dense (⋂ i, (frontier (f i '' P i))ᶜ) := by
    apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
    intro i
    rw [← (f i).image_frontier,← (f i).image_compl,dense_iff_closure_eq,
      ← (f i).image_closure,(b i).dense.closure_eq]
    rw [image_univ,(f i).surjective.range_eq]
  apply Subset.antisymm
  · apply closure_minimal _ s.1.isClosed
    apply iUnion_subset
    intro a
    apply (c.open_subset_closure_inter ((f a.1).isOpenMap _ (region_open isOpen_interior a.2))).trans
    apply closure_minimal _ s.1.isClosed
    rintro _ ⟨⟨y,hy,rfl⟩,u⟩
    exact u.mp (mem_iUnion.mpr ⟨a.1,y,interior_subset (region_sub _ hy),rfl⟩)
  refine (RowGraph.Secant.simple_regular _ s).symm.subset.trans ?_
  apply closure_minimal _ isClosed_closure
  have both := dense.inter_of_isOpen_left c
    (isOpen_iInter_of_finite fun _ => isClosed_frontier.isOpen_compl)
  apply (both.open_subset_closure_inter isOpen_interior).trans
  apply closure_mono
  rintro x ⟨m,away,u⟩
  obtain ⟨i,hx⟩ := mem_iUnion.mp (u.mpr (interior_subset m))
  have u : x ∈ interior (f i '' P i) :=
    (self_diff_frontier _).subset ⟨hx,mem_iInter.mp away i⟩
  rw [← (f i).image_interior] at u
  obtain ⟨y,hy,rfl⟩ := u
  obtain ⟨a,h⟩ := region_cover hy
  exact mem_iUnion.mpr ⟨⟨i,a⟩,y,h,rfl⟩

/-- Both covers use the very same components, indexed before moving
any pieces. Ambient homeomorphisms suffice here. -/
theorem atom_cover [Finite ι] (s : SimplePolygon H) (f : ι → Plane ≃ₜ Plane)
    (b : ∀ i, SegmentCover (frontier (P i))) (c : (⋃ i, f i '' P i) = H) :
    (⋃ a : Atoms P, f a.1 '' closure (region a.2)) = H :=
  atom_cover_dense s f b (by simp [c])

theorem atom_separation (f : ι → Plane ≃ₜ Plane)
    (d : Pairwise (fun i j => Disjoint (interior (f i '' P i)) (interior (f j '' P j))))
    {a b : Atoms P} (ne : a ≠ b) :
    Disjoint (interior (f a.1 '' closure (region a.2)))
      (interior (f b.1 '' closure (region b.2))) := by
  rw [Homeomorph.image_closure,Homeomorph.image_closure]
  apply close_disjoint ((f b.1).isOpenMap _ (region_open isOpen_interior b.2))
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  by_cases m : i = j
  · subst j
    have h : x ≠ y := fun e => ne (by rw [e])
    exact disjoint_image_of_injective (f i).injective (component_disjoint h)
  have sub (i) (x : ConnectedComponents (interior (P i))) :
      f i '' region x ⊆ interior (f i '' P i) := by
    rw [← Homeomorph.image_interior]
    exact image_mono (region_sub _)
  exact (d m).mono (sub i x) (sub j y)

/-- The count is the number of components before taking closures.
The original motions act on all components of the same piece. -/
theorem atomize_dense [Fintype ι] (s : SimplePolygon H) (t : SimplePolygon G)
    (f : ι → RigidMotion) (b : ∀ i, SegmentCover (frontier (P i)))
    (c : Dense {x | x ∈ ⋃ i, P i ↔ x ∈ H})
    (r : Dense {x | x ∈ ⋃ i, (f i).toEquiv '' P i ↔ x ∈ G})
    (d : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (w : Pairwise (fun i j =>
      Disjoint (interior ((f i).toEquiv '' P i)) (interior ((f j).toEquiv '' P j)))) :
    CommonDissection InteriorConnectedPolygon H G
      (∑ i, Nat.card (ConnectedComponents (interior (P i)))) := by
  letI : ∀ i : ι, Finite (ConnectedComponents (interior (P i))) := fun i =>
    components_finite (isOpen_interior (s := P i)) ((b i).mono frontier_interior_subset)
  rw [← Nat.card_sigma]
  let e := (Finite.equivFin (Atoms P)).symm
  let body (a : Atoms P) := closure (region a.2)
  let u (i) := motionHomeo (f i)
  have left : (⋃ a, body a) = H := by
    have eq : Dense {x | x ∈ ⋃ i, Homeomorph.refl Plane '' P i ↔ x ∈ H} := by simpa using c
    simpa [body] using atom_cover_dense s (fun _ => Homeomorph.refl Plane) b eq
  have right : (⋃ a : Atoms P, (f a.1).toEquiv '' body a) = G := atom_cover_dense t u b r
  refine ⟨body ∘ e,fun i => f (e i).1,?_,(e.surjective.iUnion_comp body).trans left,
    (e.surjective.iUnion_comp (fun a => (f a.1).toEquiv '' body a)).trans right,?_,?_⟩
  · intro i
    exact closure_piece (region_open isOpen_interior _) (region_conn _)
      ((b (e i).1).mono ((region_frontier isOpen_interior _).trans frontier_interior_subset))
      s.1 (subset_closure.trans ((subset_iUnion body (e i)).trans left.subset))
  · exact fun _ _ n => close_disjoint (region_open isOpen_interior _)
      (atom_disjoint d (e.injective.ne n))
  exact fun _ _ n => atom_separation u w (e.injective.ne n)

theorem atomize [Fintype ι] (s : SimplePolygon H) (t : SimplePolygon G)
    (f : ι → RigidMotion) (b : ∀ i, SegmentCover (frontier (P i)))
    (c : (⋃ i, P i) = H) (r : (⋃ i, (f i).toEquiv '' P i) = G)
    (d : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (w : Pairwise (fun i j =>
      Disjoint (interior ((f i).toEquiv '' P i)) (interior ((f j).toEquiv '' P j)))) :
    CommonDissection InteriorConnectedPolygon H G
      (∑ i, Nat.card (ConnectedComponents (interior (P i)))) :=
  atomize_dense s t f b (by simp [c]) (by simp [r]) d w

/-- Positive area is required in every nonempty open set. This
allows both omissions and overlaps of measure zero. -/
theorem atomize_ae [Fintype ι] (s : SimplePolygon H) (t : SimplePolygon G)
    (f : ι → RigidMotion) (b : ∀ i, SegmentCover (frontier (P i)))
    (c : (⋃ i, P i) =ᵐ[volume] H) (r : (⋃ i, (f i).toEquiv '' P i) =ᵐ[volume] G)
    (d : Pairwise (fun i j => AEDisjoint volume (P i) (P j)))
    (w : Pairwise (fun i j =>
      AEDisjoint volume ((f i).toEquiv '' P i) ((f j).toEquiv '' P j))) :
    CommonDissection InteriorConnectedPolygon H G
      (∑ i, Nat.card (ConnectedComponents (interior (P i)))) := by
  have dense {U V : Set Plane} (e : U =ᵐ[volume] V) : Dense {x | x ∈ U ↔ x ∈ V} :=
    Measure.dense_of_ae (μ := volume) (e.mono fun _ h => iff_of_eq h)
  have open_dis {U V : Set Plane} (e : AEDisjoint volume U V) :
      Disjoint (interior U) (interior V) :=
    disjoint_iff_inter_eq_empty.mpr ((isOpen_interior.inter isOpen_interior).measure_zero_iff_eq_empty
      (μ := volume) |>.mp (e.mono interior_subset interior_subset))
  exact atomize_dense s t f b (dense c) (dense r) (fun _ _ h => open_dis (d h))
    (fun _ _ h => open_dis (w h))

theorem component_le_one (h : IsPreconnected U) :
    Nat.card (ConnectedComponents U) ≤ 1 := by
  have t := preconnectedSpace_iff_connectedComponent.mp
    (isPreconnected_iff_preconnectedSpace.mp h)
  have inj : Function.Injective (fun _ : ConnectedComponents U => ()) := by
    intro i j _
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe j
    exact ConnectedComponents.coe_eq_coe.mpr ((t x).trans (t y).symm)
  simpa using Nat.card_le_card_of_injective _ inj

/-- Open, closed or mixed edge conventions are allowed. Pieces of
empty interior may be discarded. -/
theorem reduce_components {n : ℕ} (s : SimplePolygon H) (t : SimplePolygon G)
    (d : CommonDissection (fun A => SegmentCover (frontier A) ∧
      IsPreconnected (interior A)) H G n) :
    ∃ k ≤ n, CommonDissection InteriorConnectedPolygon H G k := by
  obtain ⟨P,f,b,c,r,d,w⟩ := d
  refine ⟨_,?_,atomize s t f (fun i => (b i).1) c r d w⟩
  simpa using Finset.sum_le_card_nsmul Finset.univ
    (fun i => Nat.card (ConnectedComponents (interior (P i)))) 1
    (fun i _ => component_le_one (b i).2)

end
end PolygonDissection.Research.Filling
end

section
-- Source: PolygonDissection/Research/Filling/Layer.lean
-- import hoisted: import PolygonDissection.Research.Filling.Partition

/-! # A proper filled piece with holes in a dissection of size at most three -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

variable {n : ℕ} {P : Fin n → Set Plane} {i j k : Fin n}

theorem Envelope.inner_or_outer (e : Envelope A F) (reg : core V = V)
    (conn : IsConnected (interior V)) (avoid : Disjoint (interior V) A) :
    V ⊆ F ∨ Disjoint V (interior F) := by
  rw [← reg]
  rcases e.side conn.2 avoid with h|h
  · exact .inl (closure_minimal (h.trans interior_subset) e.compact.isClosed)
  exact .inr ((disjoint_compl_left.mono h interior_subset).closure_left isOpen_interior)

theorem Envelope.away (e : Envelope A F) (z : x ∈ F) (miss : x ∉ A) :
    x ∈ interior F :=
  Classical.byContradiction fun h => miss (e.boundary ⟨subset_closure z,h⟩)

/-- A proper filled piece with holes has one inner piece and one
outer piece. The inner piece is intrinsically recoverable. -/
structure Layer (H : Set Plane) (P : Fin n → Set Plane) (F : Set Plane)
    (i j k : Fin n) : Prop where
  distinct : j ≠ i ∧ k ≠ i ∧ j ≠ k
  all : ∀ l, l = i ∨ l = j ∨ l = k
  inner : P j = closure (F \ P i)
  outer : Disjoint (interior F) (P k)
  cover : F ∪ P k = H

namespace Partition
variable (d : Partition H P)
include d

theorem layer (h : n ≤ 3) (e : Envelope (P i) F) (hole : F ≠ P i) (proper : F ≠ H) :
    ∃ j k, Layer H P F i j k := by
  have sub := d.contained e
  obtain ⟨x,hx,miss⟩ := Set.not_subset.mp (show ¬ F ⊆ P i from
    fun h => hole (h.antisymm e.subset))
  obtain ⟨j,hj⟩ := mem_iUnion.mp (d.cover.symm.subset (sub hx))
  have ji : j ≠ i := by rintro rfl; exact miss hj
  have js : P j ⊆ F :=
    (e.inner_or_outer (d.reg j) (d.conn j) (d.dis ji)).resolve_right fun a =>
      Set.disjoint_left.mp a hj (e.away hx miss)
  obtain ⟨y,hy,off⟩ := Set.not_subset.mp (show ¬ H ⊆ F from
    fun h => proper (sub.antisymm h))
  obtain ⟨k,hk⟩ := mem_iUnion.mp (d.cover.symm.subset hy)
  have ki : k ≠ i := by rintro rfl; exact off (e.subset hk)
  have jk : j ≠ k := by rintro rfl; exact off (js hk)
  have sep := ((e.inner_or_outer (d.reg k) (d.conn k) (d.dis ki)).resolve_left
    fun a => off (a hk)).symm
  have all (l : Fin n) : l = i ∨ l = j ∨ l = k := by
    have t : ({i,j,k} : Finset (Fin n)) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by simpa [Ne.symm ji, Ne.symm ki, jk] using h)
    simpa using (show l ∈ ({i,j,k} : Finset (Fin n)) by rw [t];simp)
  refine ⟨j,k,⟨ji,ki,jk⟩,all,Subset.antisymm ?_ ?_,sep,
    Subset.antisymm (union_subset sub (d.sub k)) ?_⟩
  · exact (d.reg j).symm.subset.trans (closure_mono
      fun _ a => ⟨js (interior_subset a),Set.disjoint_left.mp (d.dis ji) a⟩)
  · apply closure_minimal _ (d.piece j).isClosed
    rintro z ⟨m,w⟩
    obtain ⟨l,a⟩ := mem_iUnion.mp (d.cover.symm.subset (sub m))
    rcases all l with rfl|rfl|rfl
    · exact (w a).elim
    · exact a
    exact (Set.disjoint_left.mp sep (e.away m w) a).elim
  intro z m
  obtain ⟨l,a⟩ := mem_iUnion.mp (d.cover.symm.subset m)
  rcases all l with rfl|rfl|rfl
  · exact .inl (e.subset a)
  · exact .inl (js a)
  exact .inr a

/-- The outer piece cannot itself have a hole unless it encloses
the whole host. A nested pair of proper holes would need more pieces. -/
theorem simple_outer (e : Envelope (P i) F) (lay : Layer H P F i j k)
    (proper : ∀ V, Envelope (P k) V → V ≠ H) : SimplePolygon (P k) := by
  obtain ⟨V,a⟩ := d.fills k
  have ins := e.connected (d.reg i) (d.conn i)
    (e.polygonal (d.reg i) (of_boundary (d.poly i)))
  rcases a.inner_or_outer (e.regular (d.reg i)) ins lay.outer with sub|sep
  · exact (proper V a ((d.contained a).antisymm <|
      lay.cover.symm.subset.trans (union_subset sub a.subset))).elim
  have t : V = P k := by
    apply Subset.antisymm _ a.subset
    intro x m
    by_contra miss
    have v := lay.cover.symm.subset (d.contained a m)
    exact Set.disjoint_left.mp sep (v.resolve_right miss) (a.away m miss)
  exact t ▸ d.simple a

end Partition

end
end PolygonDissection.Research.Filling
end

section
-- Source: PolygonDissection/Research/RowGraph/Sector.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.ConvexHost
-- import hoisted: import PolygonDissection.Research.EndpointGeometry.TwoShores
-- import hoisted: import PolygonDissection.LeafRawVertexProfile

/-! # Local angle mass and the omitted sectors

At an actual vertex there is at most one omitted sector. The excess
of this sector over π is the turn at the host corner. A subdivision
point with no retained sector has degree two.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open scoped BigOperators
namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

variable {p : Plane}
local notation "S" => trueSectors D

/-- At least one of the pieces has a true corner here. -/
def Active (p : Plane) : Prop := (S p).Nonempty

/-- Sum of all real corner angles in units of π. -/
def mass (p : Plane) : ℝ := (∑ e ∈ S p, sectorAngle D p e) / Real.pi

def omitted (p : Plane) := (S p)ᶜ

def Mark (p : Plane) := Active w p ∧ p ∉ corners w ∧ mass w p = 1

theorem sector_mem (d : Fiber D p) :
    d ∈ S p ↔ d.val.1 ≠ none ∧ EndpointGeometry.IsCorner w d.val := by
  rw [mem_trueSectors,EndpointGeometry.IsCorner,d.property]

theorem active_vertex (hp : Active w p) : p ∈ w.vertices := by
  obtain ⟨d,_⟩ := hp
  exact d.property ▸ w.start_mem_vertices d.val

theorem active_piece : Active w p ↔ ∃ i, trueCorner (P i) p := w.sector_present p

theorem active_true {d : O} (hd : d.1 ≠ none) (ht : EndpointGeometry.IsCorner w d) :
    Active w (w.data.start d) :=
  ⟨⟨d,rfl⟩,(sector_mem w _).mpr ⟨hd,ht⟩⟩

theorem active_start (i : Piece w) : Active w (w.edges.p i.val) :=
  active_true w (real_ne w i) i.val.property

theorem active_end (i : Piece w) : Active w (w.edges.q i.val) :=
  active_true w (fun e => real_ne w i ((LeafTrueRuns.nextTrue_owner D i.val).symm.trans e))
    (truePerm D i.val).property

theorem flat (d : Fiber D p) : ¬ EndpointGeometry.IsCorner w d.val ↔
    sectorAngle D p d = Real.pi := by
  rw [← angle_on_fiber]
  exact LeafAngleSupply.flat_iff D w.vertices w.size w.distinct w.boundary
    w.intersections w.exactParams w.vertex_mem d.val

theorem omit_count (p : Plane) :
    (S p).card + (omitted w p).card = Fintype.card (Fiber D p) :=
  Finset.card_add_card_compl _

theorem star_two (d : O) : 2 ≤ Fintype.card (Fiber D (w.data.start d)) := by
  apply Fintype.one_lt_card_iff.mpr
  exact ⟨⟨_,w.data.rho_start d⟩,⟨d,rfl⟩,fun e => w.data.rho_ne _ (congrArg Subtype.val e)⟩

include B

theorem active_corner (hp : p ∈ corners w) : Active w p := by
  obtain ⟨d,hd,ext⟩ := (B.profile w).cover p hp
  let c : X := ⟨d,((B.profile w).stop _ ext).mpr (hd.symm ▸ hp)⟩
  let a := nextSector w (B.rays w) c
  have ra : a.val.1 ≠ none := fun e => next_owner_ne w (B.rays w) c (e.trans ext.symm)
  have ea : w.data.start a.val = p := (next_start w (B.rays w) c).trans hd
  exact ea ▸ active_true w ra a.property

theorem mass_pos (hp : Active w p) : 0 < mass w p :=
  div_pos (Finset.sum_pos (fun d _ => B.positive w p d) hp)
    Real.pi_pos

theorem mass_sum (hp : p ∈ w.vertices) :
    mass w p * Real.pi + ∑ d ∈ omitted w p, sectorAngle D p d = 2 * Real.pi := by
  rw [mass,div_mul_cancel₀ _ Real.pi_ne_zero,omitted,Finset.sum_add_sum_compl]
  letI := w.fiber_nonempty p hp
  exact Secant.angle_sum D w.vertices w.size w.distinct w.boundary w.intersections w.exactParams
    w.vertex_mem B.apart p

theorem omitted_large (d : Fiber D p) (ho : d ∈ omitted w p) : Real.pi ≤ sectorAngle D p d := by
  by_cases he : d.val.1 = none
  · rw [← angle_on_fiber]
    exact B.exterior_angle w d.val he
  exact ((flat w d).mp (fun ht => (Finset.mem_compl.mp ho) ((sector_mem w _).mpr ⟨he,ht⟩))).ge

theorem omitted_bound (hp : p ∈ w.vertices) :
    mass w p + (omitted w p).card ≤ 2 := by
  have bound := Finset.sum_le_sum (s := omitted w p) (fun d hd => B.omitted_large w d hd)
  rw [Finset.sum_const,nsmul_eq_mul] at bound
  apply le_of_mul_le_mul_right _ Real.pi_pos
  rw [add_mul,← B.mass_sum w hp]
  exact add_le_add (le_refl _) bound

theorem omitted_unique (hp : Active w p) : (omitted w p).card ≤ 1 := by
  have le := B.omitted_bound w (active_vertex w hp)
  have lt : ((omitted w p).card : ℝ) < 2 := by linarith [B.mass_pos w hp]
  have lt' : (omitted w p).card < 2 := by exact_mod_cast lt
  omega

theorem inactive_degree (hv : p ∈ w.vertices) (empty : ¬ Active w p) :
    Fintype.card (Fiber D p) = 2 := by
  have eq := Finset.not_nonempty_iff_eq_empty.mp empty
  have b := B.omitted_bound w hv
  simp only [mass,omitted,eq,Finset.sum_empty,zero_div,Finset.compl_empty,Finset.card_univ,
    zero_add] at b
  have le : Fintype.card (Fiber D p) ≤ 2 := by exact_mod_cast b
  obtain ⟨d,hd⟩ := (w.fiber_nonempty p hv).some
  exact le.antisymm (hd ▸ star_two w d)

theorem omitted_eq (hp : Active w p) {d : Fiber D p} (hd : d ∈ omitted w p) :
    omitted w p = {d} :=
  Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hd,fun _ he => Finset.card_le_one.mp (B.omitted_unique w hp) _ he _ hd⟩

/-- At a host corner the exterior already uses the only possible
omission. No real face can supply a flat sector there. -/
theorem sharp (hp : p ∈ corners w) : AllTrueAt w p := by
  obtain ⟨x,h,e⟩ := (B.profile w).cover p hp
  have a : EndpointGeometry.IsCorner w x := ((B.profile w).stop x e).mpr (h.symm ▸ hp)
  intro y k
  by_contra no
  have g : (⟨x,h⟩ : Fiber D p) ∈ omitted w p :=
    Finset.mem_compl.mpr fun u => ((sector_mem w _).mp u).1 e
  have t : (⟨y,k⟩ : Fiber D p) ∈ omitted w p :=
    Finset.mem_compl.mpr fun u => no ((sector_mem w _).mp u).2
  rw [B.omitted_eq w (B.active_corner w hp) g,Finset.mem_singleton] at t
  have eq : y = x := congrArg Subtype.val t
  exact no (eq.symm ▸ a)

theorem mass_one_gap (hp : Active w p) {d : Fiber D p} (hd : d ∈ omitted w p) :
    mass w p * Real.pi + sectorAngle D p d = 2 * Real.pi := by
  have eq := B.mass_sum w (active_vertex w hp)
  rwa [B.omitted_eq w hp hd,Finset.sum_singleton] at eq

theorem mass_at_corner (hp : p ∈ corners w) (d : Fiber D p) (hd : d.val.1 = none) :
    mass w p * Real.pi + rawAngle D d.val = 2 * Real.pi ∧ mass w p < 1 := by
  have hm := B.mass_one_gap w (B.active_corner w hp) (d := d)
    (Finset.mem_compl.mpr (fun a => ((sector_mem w _).mp a).1 hd))
  rw [← angle_on_fiber] at hm
  refine ⟨hm,lt_of_mul_lt_mul_right ?_ Real.pi_pos.le⟩
  linarith [B.exterior_reflex w d.val hd (B.sharp w hp _ d.property)]

theorem corner_mass (hp : p ∈ corners w) : 0 < mass w p ∧ mass w p < 1 := by
  obtain ⟨d,hp',hd⟩ := (B.profile w).cover _ hp
  exact ⟨B.mass_pos w (B.active_corner w hp),(B.mass_at_corner w hp ⟨_,hp'⟩ hd).2⟩

theorem mass_off (hp : Active w p) (n : p ∉ corners w) :
    (omitted w p = ∅ ∧ mass w p = 2) ∨
    ∃ d : Fiber D p, omitted w p = {d} ∧ ¬ EndpointGeometry.IsCorner w d.val ∧ mass w p = 1 := by
  rcases (omitted w p).eq_empty_or_nonempty with emp|⟨d,hd⟩
  · have e := B.mass_sum w (active_vertex w hp)
    rw [emp,Finset.sum_empty,add_zero] at e
    exact .inl ⟨emp,mul_right_cancel₀ Real.pi_ne_zero e⟩
  right
  have nf : ¬ EndpointGeometry.IsCorner w d.val := by
    intro tt
    by_cases c : d.val.1 = none
    · exact n (d.property ▸ ((B.profile w).stop _ c).mp tt)
    exact (Finset.mem_compl.mp hd) ((sector_mem w _).mpr ⟨c,tt⟩)
  refine ⟨d,B.omitted_eq w hp hd,nf,mul_right_cancel₀ Real.pi_ne_zero ?_⟩
  linarith [B.mass_one_gap w hp hd,(flat w d).mp nf]

theorem mark_iff (hp : Active w p) :
    Mark w p ↔ ∃ d : Fiber D p, ¬ EndpointGeometry.IsCorner w d.val := by
  constructor
  · intro m
    rcases B.mass_off w hp m.2.1 with ⟨_,two⟩|⟨d,_,n,_⟩
    · linarith [m.2.2]
    exact ⟨d,n⟩
  rintro ⟨d,n⟩
  have nc : p ∉ corners w := fun a => n (B.sharp w a _ d.property)
  refine ⟨hp,nc,?_⟩
  rcases B.mass_off w hp nc with ⟨em,_⟩|⟨_,_,_,m⟩
  · have : d ∈ omitted w p := Finset.mem_compl.mpr (fun c => n ((sector_mem w d).mp c).2)
    simp [em] at this
  exact m

end Tiling

end
end PolygonDissection.Research.RowGraph
end

section
-- Source: PolygonDissection/Research/Filling/Coarsen.lean
-- import hoisted: import PolygonDissection.Research.Filling.Layer

/-! # Coarsening at most three pieces with connected interiors -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

variable {n : ℕ} {P : Fin n → Set Plane} {i j k : Fin n}

/-- Cancel a common image, allowing unrelated orientations. -/
theorem exchanged (f g h : RigidMotion) (eq : f.toEquiv '' U = g.toEquiv '' V) :
    RigidImage V (h.toEquiv '' U) := by
  refine ⟨⟨(g.toEquiv.trans f.toEquiv.symm).trans h.toEquiv,?_⟩,?_⟩
  · intro x y
    simp only [Equiv.trans_apply,h.preserves]
    rw [← f.preserves (f.toEquiv.symm _) (f.toEquiv.symm _),Equiv.apply_symm_apply,Equiv.apply_symm_apply,g.preserves]
  change (h.toEquiv ∘ f.toEquiv.symm ∘ g.toEquiv) '' V = _
  rw [image_comp,image_comp,← eq,Equiv.symm_image_image]

variable {f : Fin n → RigidMotion}

/-- The label of the inner piece may change. Its shape cannot.
Cancellation then identifies the shape of the other piece. -/
theorem Layer.match_outer {u v : Fin n} (a : Layer H P F i j k)
    (b : Layer G (fun l => (f l).toEquiv '' P l) ((f i).toEquiv '' F) i u v) :
    RigidImage (P k) ((f v).toEquiv '' P v) := by
  have t : (f i).toEquiv '' P j = (f u).toEquiv '' P u := by
    rw [a.inner,b.inner]
    rw [← image_diff (f i).toEquiv.injective]
    exact (motionHomeo (f i)).image_closure _
  rcases (a.all v).resolve_left b.distinct.2.1 with rfl|rfl
  · have uk : u = k := ((a.all u).resolve_left b.distinct.1).resolve_left b.distinct.2.2
    subst u
    exact exchanged _ _ _ t
  exact ⟨_,rfl⟩

theorem one_piece (s : SimplePolygon H) (h : RigidImage H G) :
    CommonDissection SimplePolygon H G 1 := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨fun _ => H,fun _ => f,fun _ => s,iUnion_const _,iUnion_const _,
    fun _ _ n => (n (Subsingleton.elim ..)).elim,fun _ _ n => (n (Subsingleton.elim ..)).elim⟩

theorem two_pieces (s : SimplePolygon A) (t : SimplePolygon F)
    (r : RigidImage A U) (w : RigidImage F V)
    (left : Disjoint (interior A) (interior F))
    (right : Disjoint (interior U) (interior V)) :
    CommonDissection SimplePolygon (A ∪ F) (U ∪ V) 2 := by
  obtain ⟨f,rfl⟩ := r
  obtain ⟨g,rfl⟩ := w
  have cover (X : Fin 2 → Set Plane) : (⋃ i, X i) = X 0 ∪ X 1 := by
    ext
    simp [Fin.exists_fin_two]
  have dis (X : Fin 2 → Set Plane) (h : Disjoint (interior (X 0)) (interior (X 1))) :
      Pairwise (fun i j => Disjoint (interior (X i)) (interior (X j))) := by
    intro i j n
    fin_cases i <;> fin_cases j
    · exact (n rfl).elim
    · exact h
    · exact h.symm
    exact (n rfl).elim
  refine ⟨![A,F],![f,g],Fin.forall_fin_two.mpr ⟨s,t⟩,cover _,cover _,dis _ left,dis _ right⟩

/-- A family with at most three interior-connected pieces can be
replaced by simple polygons without increasing the number of pieces.

If a hole remains after regularization, either the hosts are
congruent or a two-piece witness suffices. No identification of
the indices occupying the same hole in both placements is assumed. -/
theorem coarsen (s : SimplePolygon H) (t : SimplePolygon G) (h : n ≤ 3)
    (m : CommonDissection InteriorConnectedPolygon H G n) :
    ∃ k ≤ n, CommonDissection SimplePolygon H G k := by
  obtain ⟨P,f,d,b⟩ := both_partitions s t m
  have full {i : Fin n} {F} (e : Envelope (P i) F) :
      F = H ↔ (f i).toEquiv '' F = G := by
    have r : Envelope ((f i).toEquiv '' P i) ((f i).toEquiv '' F) :=
      e.transport (motionHomeo (f i))
    rw [d.full_iff e,b.full_iff r,
      ProblemArea.area_rigid_image,d.equal_area b]
  by_cases complete : ∃ i F, Envelope (P i) F ∧ F = H
  · obtain ⟨i,F,e,eq⟩ := complete
    subst F
    exact ⟨1,Nat.zero_lt_of_lt i.isLt,one_piece s ⟨f i,(full e).mp rfl⟩⟩
  push_neg at complete
  by_cases holes : ∃ i F, Envelope (P i) F ∧ F ≠ P i
  · obtain ⟨i,F,e,hole⟩ := holes
    have prop := complete i F e
    obtain ⟨j,k,a⟩ := d.layer h e hole prop
    obtain ⟨u,l,c⟩ := b.layer h (e.transport (motionHomeo (f i)))
      (fun eq => hole ((f i).toEquiv.injective.image_injective eq)) ((full e).not.mp prop)
    have size : 2 ≤ n := by have := a.distinct.1; omega
    refine ⟨2,size,?_⟩
    rw [← a.cover,← c.cover]
    exact two_pieces (d.simple e) (d.simple_outer e a (complete k))
      ⟨f i,rfl⟩ (a.match_outer c) (a.outer.mono_right interior_subset)
      (c.outer.mono_right interior_subset)
  push_neg at holes
  refine ⟨n,le_rfl,P,f,?_,d.cover,b.cover,
    fun _ _ m => (d.dis m).mono_right interior_subset,
    fun _ _ m => (b.dis m).mono_right interior_subset⟩
  intro i
  obtain ⟨F,e⟩ := d.fills i
  exact holes i F e ▸ d.simple e

/-- For any two simple polygon hosts, minimum piece counts agree
through three for these two conventions, even for nonconvex hosts. -/
theorem at_most_iff (s : SimplePolygon H) (t : SimplePolygon G) (h : n ≤ 3) :
    (∃ k ≤ n, CommonDissection InteriorConnectedPolygon H G k) ↔
    (∃ k ≤ n, CommonDissection SimplePolygon H G k) := by
  constructor
  · rintro ⟨k,m,d⟩
    obtain ⟨l,e,c⟩ := coarsen s t (m.trans h) d
    exact ⟨l,e.trans m,c⟩
  rintro ⟨k,m,P,f,p,c⟩
  exact ⟨k,m,P,f,fun i => interior_piece (p i),c⟩

theorem reduce (s : SimplePolygon H) (t : SimplePolygon G) :
    AtMostThree InteriorConnectedPolygon H G → AtMostThree SimplePolygon H G :=
  (at_most_iff s t le_rfl).mp

end
end PolygonDissection.Research.Filling
end

section
-- Source: PolygonDissection/Research/RowGraph/Rim.lean
-- Modified for Lean 4.32.2 by the RegularJordan port; upstream 757b4a18, Apache-2.0.
-- import hoisted: import PolygonDissection.Research.RowGraph.Sector

/-! # Classification before deleting the exterior edges

A full row lies on the boundary iff it contains an exterior
edge. In that case the exterior edge constitutes an entire
bank and all the pieces traverse the opposite bank. Propagation
uses only the two intervals at a joint and convexity of the host.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data
variable (h : RayUnique w)
local notation "σ" => follow w h
open Equiv.Perm

/-- A property of the actual segment, including its endpoints. -/
def Rim (i : X) := segment ℝ (w.edges.p i) (w.edges.q i) ⊆ frontier H

theorem rim_flag (i : X) (b : Bool) : Outer w (i,b) ↔ Rim w i := by
  cases b
  · rfl
  change segment ℝ (w.edges.q i) (w.edges.p i) ⊆ frontier H ↔ _
  rw [segment_symm];rfl

include B

theorem exterior_rim {i : X} (ext : w.edges.owner i = none) : Rim w i := by
  have hf := (w.edges.edge i).2.2.2.1
  rw [ext, Secant.outside_frontier B.host] at hf
  exact hf

theorem edge_mem (i : X) : w.edges.p i ∈ H ∧ w.edges.q i ∈ H := by
  by_cases e : w.edges.owner i = none
  · have m := (B.exterior_rim w e).trans B.host.1.isClosed.frontier_subset
    exact ⟨m (left_mem_segment ..),m (right_mem_segment ..)⟩
  obtain ⟨j,f⟩ := Option.ne_none_iff_exists'.mp e
  have m := (w.edges.edge i).2.2.2.1
  rw [f] at m
  have p : P j ⊆ H := B.cover ▸ subset_iUnion P j
  have u := (m.trans (B.pieces j).1.isClosed.frontier_subset).trans p
  exact ⟨u (left_mem_segment ..),u (right_mem_segment ..)⟩

theorem dichotomy (i : X) : Rim w i ∨ openSegment ℝ (w.edges.p i) (w.edges.q i) ⊆ interior H :=
  chord_dichotomy B.convex (B.edge_mem w i).1 (B.edge_mem w i).2

theorem rim_iff (i : X) :
    Rim w i ↔ ¬ openSegment ℝ (w.edges.p i) (w.edges.q i) ⊆ interior H := by
  refine ⟨fun r into => ?_,or_iff_not_imp_right.mp (B.dichotomy w i)⟩
  have hz : (1/2 : ℝ) • w.edges.p i + (1/2 : ℝ) • w.edges.q i ∈
      openSegment ℝ (w.edges.p i) (w.edges.q i) := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  exact (r (openSegment_subset_segment ℝ _ _ hz)).2 (into hz)

omit B in
/-- A straight joint is strictly between the other two endpoints. -/
theorem straight_between {x : X} (mark : ¬ Fold w h x) :
    w.edges.q x ∈ openSegment ℝ (w.edges.p x) (w.edges.q (σ x)) := by
  obtain ⟨r,hr,eq⟩ := straight_ratio w h x mark
  unfold chord at eq
  rw [follow_point] at eq
  have b : 0 < 1 + r := by positivity
  let t := (1+r)⁻¹
  have t0 : 0 < t := inv_pos.mpr b
  have t1 : t < 1 := (inv_lt_one₀ b).mpr (by linarith)
  refine ⟨1-t,t,sub_pos.mpr t1,t0,sub_add_cancel ..,?_⟩
  refine (LeafRawBridge.mix_eq_edgePoint _ _ t).trans ?_
  apply vector_inj (w.edges.p x)
  rw [vector_edgePoint,← vector_add _ (w.edges.q x),eq,← one_add_mul,← mul_assoc]
  have z : (1:ℂ) + r ≠ 0 := by exact_mod_cast b.ne'
  simp [t,z]

/-- At a straight joint on the boundary both intervals belong to the
same supporting face. The entire chord through the joint is exposed. -/
theorem straight_rim {x : X} (mark : ¬ Fold w h x) (hp : w.edges.q x ∈ frontier H) :
    Rim w x ∧ Rim w (σ x) := by
  have mid := straight_between w h mark
  have line := (chord_dichotomy B.convex (B.edge_mem w x).1 (B.edge_mem w (σ x)).2).resolve_right
    (fun m => hp.2 (m mid))
  have m := openSegment_subset_segment ℝ _ _ mid
  rw [Rim,Rim,follow_point]
  exact ⟨((convex_segment _ _).segment_subset (left_mem_segment ..) m).trans line,
    ((convex_segment _ _).segment_subset m (right_mem_segment ..)).trans line⟩

theorem rim_at_mark {x : X} (mark : ¬ Fold w h x) (hp : w.edges.q x ∈ frontier H) :
    Rim w x := (B.straight_rim w h mark hp).1

/-- A fold on the boundary overlaps in positive length. The bend
has exactly two owners on that subsegment, one the exterior. -/
theorem rim_bend {i : X} (r : Rim w i) (f : Fold w h i) :
    Rim w (σ i) ∧ (w.edges.owner i = none ∨ w.edges.owner (σ i) = none) := by
  have ha := (germ_ray w (i,true)).trans
    (congrArg (fun a => (ray D a).arg) ((fold_iff_germ w h i).mp f))
  have hd : (vector (w.edges.q i) (w.edges.p i)).arg =
      (vector (w.edges.p (σ i)) (w.edges.q (σ i))).arg := ha.trans (first_ray w _).symm
  unfold Rim at r
  rw [← follow_point w h i] at hd r
  obtain ⟨z,hz,hs⟩ := openSegments_meet (a := w.edges.p (σ i))
    (b := w.edges.p i) (by rw [follow_point]; exact (w.edges.edge _).1.symm)
    (w.edges.edge _).1 hd
  rw [segment_symm] at r
  constructor
  · exact (B.rim_iff w _).mpr (fun into => (r (openSegment_subset_segment ℝ _ _ hz)).2 (into hs))
  have ne : w.edges.p (σ i) ≠ z := by
    rintro e
    rw [← e] at hs
    exact (w.edges.edge _).1 (left_mem_openSegment_iff.mp hs)
  obtain ⟨x,hx,off⟩ := LeafOverlapGeometry.segment_avoids_finite w.vertices _ _ ne
  have sub := (convex_segment _ _).segment_subset (left_mem_segment ..)
    (openSegment_subset_segment ℝ _ _ hz) hx
  have far := (convex_segment _ _).segment_subset (left_mem_segment ..)
    (openSegment_subset_segment ℝ _ _ hs) hx
  have left : x ∈ segment ℝ (w.edges.p i) (w.edges.q i) := by
    rwa [segment_symm,← follow_point]
  have out : x ∈ withExterior H P none :=
    (B.closed _).frontier_subset (by rw [Secant.outside_frontier B.host]; exact r sub)
  exact (B.two_owners w x off _ _ none (follow_owner w h i).symm
    ((B.closed _).frontier_subset ((w.edges.edge i).2.2.2.1 left))
    ((B.closed _).frontier_subset ((w.edges.edge (σ i)).2.2.2.1 far)) out).imp Eq.symm Eq.symm

theorem rim_next {i : X} (r : Rim w i) : Rim w (σ i) := by
  by_cases f : Fold w h i
  · exact (B.rim_bend w h r f).1
  exact (B.straight_rim w h f (r (right_mem_segment ..))).2

theorem rim_same {i j : X} (eq : (σ).SameCycle i j) : Rim w i ↔ Rim w j :=
  ⟨fun r => along_cycle eq r (fun _ _ => B.rim_next w h),
    fun r => along_cycle eq.symm r (fun _ _ => B.rim_next w h)⟩

theorem rim_fold {i : X} (r : Rim w i) :
    Fold w h i ↔ w.edges.owner i = none ∨ w.edges.owner (σ i) = none := by
  constructor
  · exact fun f => (B.rim_bend w h r f).2
  · intro e
    apply fold_of_all_true w h i
    apply B.sharp w
    rcases e with e|e
    · exact B.corner_out w _ e
    · rw [← follow_point w h i]
      exact B.corner_in w _ e

theorem rim_cycle {i : X} :
    Rim w i ↔ ∃ e, (σ).SameCycle i e ∧ w.edges.owner e = none := by
  refine ⟨fun hi => ?_,fun ⟨e,s,he⟩ => (B.rim_same w h s).mpr (B.exterior_rim w he)⟩
  obtain ⟨A⟩ := charts_exist w h
  obtain ⟨x,_,sx,_,_,_,_,fold⟩ := A.order i
  have f := (fold x sx).mpr (.inl rfl)
  rcases (B.rim_fold w h ((B.rim_same w h sx).mp hi)).mp f with e|e
  · exact ⟨x,sx,e⟩
  exact ⟨σ x,sameCycle_apply_right.mpr sx,e⟩

theorem exterior_unique {i j : X} (s : (σ).SameCycle i j)
    (hi : w.edges.owner i = none) (hj : w.edges.owner j = none) : i = j := by
  obtain ⟨A⟩ := charts_exist w h
  obtain ⟨x,y,_,_,_,_,_,fold⟩ := A.order i
  have fi := (fold i .rfl).mp ((B.rim_fold w h (B.exterior_rim w hi)).mpr (.inl hi))
  have fj := (fold j s).mp ((B.rim_fold w h (B.exterior_rim w hj)).mpr (.inl hj))
  have prev : (σ).SameCycle i ((σ).symm i) := sameCycle_inv_apply_right.mpr .rfl
  have hp : w.edges.owner (σ ((σ).symm i)) = none := by rw [Equiv.apply_symm_apply,hi]
  have fp := (fold _ prev).mp ((B.rim_fold w h
    ((B.rim_same w h prev).mp (B.exterior_rim w hi))).mpr (.inr hp))
  have a : (σ).symm i ≠ i := fun e => follow_owner w h _ (hp.trans (by rw [e,hi]))
  have b : (σ).symm i ≠ j := fun e => follow_owner w h _ (hp.trans (by rw [e,hj]))
  rcases fp with e|e
  · exact (fi.resolve_left (fun c => a (e.trans c.symm))).trans
      (fj.resolve_left (fun c => b (e.trans c.symm))).symm
  · exact (fi.resolve_right (fun c => a (e.trans c.symm))).trans
      (fj.resolve_right (fun c => b (e.trans c.symm))).symm

theorem rim_bank (A : Charts w h) {i : X} (r : Rim w i) :
    Up (σ) A.pos i ↔ w.edges.owner i ≠ none := by
  obtain ⟨e,ie,he⟩ := (B.rim_cycle w h).mp r
  obtain ⟨j,ej,hj,dn⟩ := A.outer e he
  rw [← A.finish] at dn
  apply along_cycle (ie.trans ej).symm
    (P := fun x => Up (σ) A.pos x ↔ w.edges.owner x ≠ none)
  · exact iff_of_false (not_lt.mpr dn.le) (not_not.mpr hj)
  intro k jk ih
  have ff := (A.fold_iff k).symm.trans
    (B.rim_fold w h ((B.rim_same w h jk).mp (B.exterior_rim w hj)))
  have own := follow_owner w h k
  by_cases k0 : w.edges.owner k = none
  · have up : ¬ Up (σ) A.pos k := fun u => ih.mp u k0
    have v := ff.mpr (.inl k0)
    exact iff_of_true (by by_contra dn; exact v (propext (iff_of_false up dn))) (k0 ▸ own)
  · have up := ih.mpr k0
    refine ⟨fun u e => ff.mpr (.inr e) (propext (iff_of_true up u)),fun ne => ?_⟩
    have eq : Up (σ) A.pos k = Up (σ) A.pos (σ k) := by
      by_contra n
      exact ne ((ff.mp n).resolve_left k0)
    exact eq.mp up
end Tiling

end
end PolygonDissection.Research.RowGraph
end
