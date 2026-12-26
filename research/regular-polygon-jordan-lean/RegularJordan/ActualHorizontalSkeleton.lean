import RegularJordan.ActualHorizontalDegree

/-! The old physical resource at every retained point, obtained from the
one rim and the two specified real crosscuts of the actual partition. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.Horizontal
open Set CurvedDudeney RegularPolygonJordan.Physical
open scoped Classical
variable {X : Set Plane} {P : Fin 3 → Set Plane}
def resource (T : TwoCuts X P) (x : Plane) : ℕ :=
  if x∈frontier X then (owners P x).card-1 else if x∈innerSites T then 1 else 0
def cutMass (a : Arc) (x : Plane) : ℕ :=
  if x=a.start ∨ x=a.finish then 1 else if x∈a.carrier then 2 else 0

theorem degree_from_cuts (h : Partition X P) (T : TwoCuts X P) {x : Plane}
    (onGraph : x∈skeleton X P) :
    (if x∈frontier X then 2 else 0) + (cutMass T.first.cut.arc x + cutMass T.second.cut.arc x) =
      2+resource T x := by
  have e1 : (x=T.first.cut.arc.start ∨ x=T.first.cut.arc.finish) ↔ x∈Alpha.firstEndpoints T := by
    simp only [Alpha.firstEndpoints,Finset.mem_insert,Finset.mem_singleton]
  have e2 : (x=T.second.cut.arc.start ∨ x=T.second.cut.arc.finish) ↔ x∈Alpha.secondEndpoints T := by
    simp only [Alpha.secondEndpoints,Finset.mem_insert,Finset.mem_singleton]
  simp only [resource,cutMass,e1,e2]
  by_cases rim : x∈frontier X
  · simp only [if_pos rim,owners_card_rim h T rim,Alpha.first_cut_frontier_iff T rim,
      Alpha.second_cut_frontier_iff T rim]
    by_cases a : x∈Alpha.firstEndpoints T <;> by_cases b : x∈Alpha.secondEndpoints T <;> simp [a,b]
  · rw [if_neg rim,if_neg rim,zero_add]
    have onCut : x∈T.first.cut.arc.carrier ∨ x∈T.second.cut.arc.carrier := by
      rw [skeleton_eq h T] at onGraph
      exact onGraph.resolve_left rim
    have host : x∈X := by
      rcases onCut with a|a
      · exact h.subset_host _ ((Alpha.twoCuts_intersections T).1.ge a).2
      · exact h.subset_host _ ((Alpha.twoCuts_intersections T).2.ge a).1
    have inside : x∈interior X := by by_contra out; exact rim ⟨subset_closure host,out⟩
    have nf : x∉Alpha.firstEndpoints T := fun z => rim (Alpha.firstEndpoints_frontier T z)
    have sn : x∈Alpha.secondEndpoints T ↔ x∈T.first.cut.arc.carrier ∧ x∈T.second.cut.arc.carrier :=
      ⟨fun z => ⟨interior_endpoint_first T z inside,second_endpoint_mem_cut T z⟩,
       fun z => both_cuts_second_endpoint T z.1 z.2⟩
    have inn : x∈innerSites T ↔ x∈Alpha.secondEndpoints T := by simp [innerSites,inside]
    simp only [if_neg nf,inn,sn]
    by_cases f : x∈T.first.cut.arc.carrier <;> by_cases s : x∈T.second.cut.arc.carrier <;> simp_all

/-- An actual labelled physical horizontal mesh for any prescribed kept
points, and its exact degree *at each* such point in the physical graph.
The graph has no virtual edges in addition to the actual closed arcs. -/
theorem actual_mesh (h : Partition X P) (hX : IsJordanPiece X) (T : TwoCuts X P)
    (M : Set Plane) (fm : M.Finite) (keep : (sites T : Set Plane) ⊆ M) :
    ∃ n m k : ℕ, ∃ G : Mesh (skeleton X P) M (Fin n ⊕ (Fin m ⊕ Fin k)),
      ∀ x∈M, x∈skeleton X P → mass G x=2+resource T x := by
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (show 1<(Alpha.firstEndpoints T).card by
    rw [Alpha.firstEndpoints_card]; decide)
  have um := keep (firstEndpoint_site h T hu).1
  have vm := keep (firstEndpoint_site h T hv).1
  have hc := (Alpha.jordanPieceTopology X hX).2.2.2.2
  obtain ⟨n,⟨rim⟩⟩ := circle_mesh hc M fm
    (Alpha.firstEndpoints_frontier T hu) (Alpha.firstEndpoints_frontier T hv) ne um vm
  have a0 : T.first.cut.arc.start∈M := keep (firstEndpoint_site h T (by simp [Alpha.firstEndpoints])).1
  have a1 : T.first.cut.arc.finish∈M := keep (firstEndpoint_site h T (by simp [Alpha.firstEndpoints])).1
  have b0 : T.second.cut.arc.start∈M := keep (secondEndpoint_site h T (by simp [Alpha.secondEndpoints])).1
  have b1 : T.second.cut.arc.finish∈M := keep (secondEndpoint_site h T (by simp [Alpha.secondEndpoints])).1
  obtain ⟨m,⟨first⟩⟩ := arc_mesh T.first.cut.arc M fm a0 a1
  obtain ⟨k,⟨last⟩⟩ := arc_mesh T.second.cut.arc M fm b0 b1
  obtain ⟨ra,rb,ab⟩ := core_curves_intersections h T
  let both := first.join last (ab.trans keep)
  have rMeet : frontier X ∩ (T.first.cut.arc.carrier ∪ T.second.cut.arc.carrier) ⊆ M := by
    rintro x ⟨rx,ha|hb⟩
    · exact keep (ra ⟨rx,ha⟩)
    · exact keep (rb ⟨rx,hb⟩)
  rw [skeleton_eq h T]
  refine ⟨n,m,k,rim.join both rMeet,fun x xm xg => ?_⟩
  rw [mass_join,mass_join,rim_mass rim hc (Alpha.firstEndpoints_frontier T hu)
      (Alpha.firstEndpoints_frontier T hv) ne um vm xm,
    arc_mass _ first fm a0 a1 xm,arc_mass _ last fm b0 b1 xm]
  exact degree_from_cuts h T (by rwa [skeleton_eq h T])

theorem resource_off_sites (h : Partition X P) (T : TwoCuts X P) {x : Plane}
    (out : x∉sites T) : resource T x=0 := by
  by_cases hr : x∈frontier X
  · rw [resource,if_pos hr]
    have lt : (owners P x).card<2 := by
      by_contra! ge
      exact out (Finset.mem_union_left _ ((mem_rimSites h T x).mpr ⟨hr,ge⟩))
    omega
  · have inside : x∉innerSites T := fun z => out (Finset.mem_union_right _ z)
    simp [resource,hr,inside]

#print axioms actual_mesh
#print axioms resource_off_sites
end RegularJordan.Horizontal
