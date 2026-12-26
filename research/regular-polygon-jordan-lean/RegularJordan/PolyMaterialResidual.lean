import RegularJordan.PolyFiniteEInput
import RegularJordan.PolyIntrinsicCut

/-! The audited retained set is a finite family of actual straight
arcs in each original material. A physical global set is an output.
The local exceptional set M may include any of the original used-color
marks, not just triple sites. No compatibility on frozen subdivisions. -/
noncomputable section
open Set CurvedDudeney RegularPolygonJordan.Physical
namespace CurvedJ3.PolyReplace
namespace MaterialCuts
variable {I : Type*}
def pose (g : I→Plane ≃ᵢ Plane) : Bool→I→Plane ≃ᵢ Plane
  | false,_ => IsometryEquiv.refl Plane
  | true,i => g i

def placed (g : I→Plane ≃ᵢ Plane) (S : I→Set Plane) (t : Bool) (i : I) : Set Plane :=
  pose g t i '' S i

theorem placed_on {P : Bool→I→Set Plane} {S : I→Set Plane}
    (g : I→Plane ≃ᵢ Plane) (hP : ∀ i,g i '' P false i=P true i)
    (hS : ∀ i,S i⊆frontier (P false i)) (t : Bool) (i : I) :
    placed g S t i ⊆ frontier (P t i) := by
  have p : pose g t i '' P false i=P t i := by
    cases t
    · exact image_id _
    · exact hP i
  have f : pose g t i '' frontier (P false i)=frontier (P t i) := by
    change (pose g t i).toHomeomorph '' frontier (P false i)=_
    rw [(pose g t i).toHomeomorph.image_frontier]
    exact congrArg frontier p
  exact (image_mono (hS i)).trans f.le

/-- No source-to-target transport of the entire physical F or Z is
assumed. Each owner has its own original source-coordinate F and Z. -/
theorem puncture {P : Bool→I→Set Plane} (g : I→Plane ≃ᵢ Plane) (hP : ∀ i,g i '' P false i=P true i)
    (F Z : I→Set Plane) (M : Bool→Set Plane)
    (hf0 : ∀ i,F i⊆frontier (P false i)) (hz0 : ∀ i,Z i⊆frontier (P false i))
    (hf : ∀ t i j x,x∈frontier (P t i)→x∈frontier (P t j)→x∉M t→
      x∈placed g F t i→x∈placed g F t j)
    (hz : ∀ t i j x,x∈frontier (P t i)→x∈frontier (P t j)→x∉M t→
      x∉placed g F t i→x∈placed g Z t i→x∈placed g F t j ∪ placed g Z t j)
    (hs : ∀ t i x,x∈frontier (P t i)→x∈M t→x∉placed g F t i→x∈placed g Z t i) (i : I) :
    g i '' (frontier (P false i) \ ((⋃ j,placed g F false j) ∪ ⋃ j,placed g Z false j)) =
      frontier (P true i) \ ((⋃ j,placed g F true j) ∪ ⋃ j,placed g Z true j) := by
  have eq (t : Bool) := physical_puncture_of_intrinsic (fun j => frontier (P t j))
    (placed g F t) (placed g Z t) (M t) (placed_on g hP hf0 t) (placed_on g hP hz0 t)
    (hf t) (hz t) (hs t) i
  rw [eq false,eq true,image_sdiff (g i).injective,image_union]
  have hfront : g i '' frontier (P false i)=frontier (P true i) := by
    change (g i).toHomeomorph '' frontier (P false i)=_
    rw [(g i).toHomeomorph.image_frontier]
    exact congrArg frontier (hP i)
  rw [hfront]
  change frontier (P true i) \ (g i '' (id '' F i) ∪ g i '' (id '' Z i))=
    frontier (P true i) \ (g i '' F i ∪ g i '' Z i)
  rw [image_id,image_id]

def parts (n : I→ℕ) (a b : ∀ i,Fin (n i)→Plane) (i : I) : Set Plane :=
  ⋃ k,segment ℝ (a i k) (b i k)

theorem material_retainer [Finite I] {P : Bool→I→Set Plane}
    (g : I→Plane ≃ᵢ Plane) (hP : ∀ i,g i '' P false i=P true i)
    (n : I→ℕ) (a b : ∀ i,Fin (n i)→Plane) (hn : ∀ i k,a i k≠b i k)
    (ho : ∀ i k,segment ℝ (a i k) (b i k)⊆frontier (P false i)) (t : Bool) :
    ∃ K : Retainers (P t), K.kept=⋃ i,placed g (parts n a b) t i := by
  let E := (i : I) × Fin (n i)
  let a' (e : E) := pose g t e.1 (a e.1 e.2)
  let b' (e : E) := pose g t e.1 (b e.1 e.2)
  have part (i : I) : placed g (parts n a b) t i=⋃ k,segment ℝ (a' ⟨i,k⟩) (b' ⟨i,k⟩) := by
    unfold placed parts
    rw [image_iUnion]
    exact iUnion_congr fun k => image_segment ℝ (pose g t i).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap _ _
  have oh (i : I) := placed_on g hP (fun j => iUnion_subset (ho j)) t i
  obtain ⟨K,hK⟩ := Retainers.of_segment_family (P := P t) a' b'
    (fun e => (pose g t e.1).injective.ne (hn _ _)) (by
      intro e
      refine ⟨e.1,?_⟩
      have hq : placed g (parts n a b) t e.1⊆frontier (P t e.1) := oh e.1
      rw [part] at hq
      exact (subset_iUnion (fun k => segment ℝ (a' ⟨e.1,k⟩) (b' ⟨e.1,k⟩)) e.2).trans hq)
  refine ⟨K,hK.trans ?_⟩
  ext x
  simp only [part,mem_iUnion]
  constructor
  · rintro ⟨⟨i,k⟩,hk⟩; exact ⟨i,k,hk⟩
  · rintro ⟨i,k,hk⟩; exact ⟨⟨i,k⟩,hk⟩

theorem site_on_material {X : Set Plane} {P : Fin 3→Set Plane} (h : Partition X P)
    (T : TwoCuts X P) {x : Plane} (hx : x∈sites T) : ∃ i,x∈frontier (P i) := by
  classical
  rcases Finset.mem_union.mp hx with hr|hi
  · rcases Finset.mem_union.mp hr with a|a
    · exact ⟨T.labels 2,(firstEndpoint_site h T a).2⟩
    · exact ⟨T.labels 0,(secondEndpoint_site h T (Finset.mem_filter.mp a).1).2.1⟩
  · exact ⟨T.labels 0,(secondEndpoint_site h T (Finset.mem_filter.mp hi).1).2.1⟩

/-- The complete prior-sections to terminal-E adapter. All its inputs are
intrinsic true segment/point data or local incidences on the *old* drawing. -/
theorem terminal {H : Bool→Set Plane} {P : Bool→Fin 3→Set Plane}
    (h : ∀ t, Partition (H t) (P t)) (hconv : ∀ t, Convex ℝ (H t))
    (T : ∀ t,TwoCuts (H t) (P t)) (g : Fin 3→Plane ≃ᵢ Plane)
    (hP : ∀ i,g i '' P false i=P true i)
    (n : Fin 3→ℕ) (a b : ∀ i,Fin (n i)→Plane) (hn : ∀ i k,a i k≠b i k)
    (ho : ∀ i k,segment ℝ (a i k) (b i k)⊆frontier (P false i))
    (Z : Fin 3→Set Plane) (fin : ∀ i,(Z i).Finite) (zOn : ∀ i,Z i⊆frontier (P false i))
    (M : Bool→Set Plane) (sitesM : ∀ t,(sites (T t) : Set Plane)⊆M t)
    (rim : ∀ t,frontier (H t)⊆⋃ i,placed g (parts n a b) t i)
    (hf : ∀ t i j x,x∈frontier (P t i)→x∈frontier (P t j)→x∉M t→
      x∈placed g (parts n a b) t i→x∈placed g (parts n a b) t j)
    (hz : ∀ t i j x,x∈frontier (P t i)→x∈frontier (P t j)→x∉M t→
      x∉placed g (parts n a b) t i→x∈placed g Z t i→x∈placed g (parts n a b) t j ∪ placed g Z t j)
    (hs : ∀ t i x,x∈frontier (P t i)→x∈M t→x∉placed g (parts n a b) t i→x∈placed g Z t i) :
    PolygonDissection.ProblemStatement.AtMostThree TerminalPiece
      (JordanDissection.PolygonalCoordinates.coords '' H false)
      (JordanDissection.PolygonalCoordinates.coords '' H true) := by
  classical
  choose K hK using material_retainer g hP n a b hn ho
  let Z' (t : Bool) := ⋃ i,placed g Z t i
  have zf (t : Bool) : (Z' t).Finite := finite_iUnion fun i => (fin i).image _
  refine finite_residual_implies_E_input h hconv T K Z' zf (fun t => (rim t).trans (hK t).ge) ?_ g hP ?_
  · intro t x hx
    obtain ⟨i,hi⟩ := site_on_material (h t) (T t) hx
    by_cases he : x∈placed g (parts n a b) t i
    · exact Or.inl ((hK t).ge (mem_iUnion.mpr ⟨i,he⟩))
    · exact Or.inr (mem_iUnion.mpr ⟨i,hs t i x hi (sitesM t hx) he⟩)
  · intro i
    rw [hK,hK]
    exact puncture g hP (parts n a b) Z M (fun j => iUnion_subset (ho j)) zOn hf hz hs i
end MaterialCuts
end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.MaterialCuts.terminal
