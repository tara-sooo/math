import CurvedJ3.PhysicalReturnCore

/-! # Original selected material skeleton and its actual outside contact saturation

States are a material label and its original point, not a combinatorial graph.
A contact is incidence of two *different* original Jordan boundaries at exactly
the same physical point, in either placement, outside both selected skeletons.
No extra contact is inserted inside a retained segment. -/
noncomputable section
namespace RegularJordan.OutsideContact
open Set Relation CurvedDudeney RegularPolygonJordan.Dynamics RegularPolygonJordan.Straight
variable {X Y : Set Plane} {D : Dissection X Y 3}

def view (D : Dissection X Y 3) : Bool → Fin 3 → Plane ≃ᵢ Plane
  | false,_ => IsometryEquiv.refl _
  | true,i => D.motion i

theorem source_frontier (t : Bool) (i : Fin 3) :
    view D t i '' frontier (D.pieces i)=frontier (piece D t i) := by
  cases t
  · exact image_id _
  · exact (D.motion i).toHomeomorph.image_frontier _

def kept (d : System D) (i : Fin 3) : Set Plane :=
  {x | SelectedAt (frontier (D.pieces i)) d.lengths x}

theorem kept_on (d : System D) (i : Fin 3) : kept d i⊆frontier (D.pieces i) := by
  rintro x ⟨A,hA,_,hx⟩; exact hA.2.1 hx

theorem placed_kept (d : System D) (t : Bool) (i : Fin 3) (x : Plane) :
    x∈view D t i '' kept d i ↔ SelectedAt (frontier (piece D t i)) d.lengths x := by
  have h (y : Plane) : y∈kept d i ↔ SelectedAt (frontier (piece D t i)) d.lengths (view D t i y) := by
    rw [←source_frontier (D := D) t i]
    exact (selected_transport (view D t i) (frontier (D.pieces i)) d.lengths y).1
  constructor
  · rintro ⟨y,hy,rfl⟩; exact (h _).mp hy
  · intro hx
    refine ⟨(view D t i).symm x,(h _).mpr (by simpa using hx),(view D t i).apply_symm_apply _⟩

theorem enumerate (d : System D) (i : Fin 3) :
    ∃ (n : ℕ) (a b : Fin n→Plane), (∀ k,a k≠b k) ∧
      (∀ k,segment ℝ (a k) (b k)⊆frontier (D.pieces i)) ∧
      kept d i=⋃ k,segment ℝ (a k) (b k) := by
  classical
  let K := {A : Set Plane | MaximalIn (frontier (D.pieces i)) A ∧ Metric.diam A ∈ d.lengths}
  have fk : K.Finite := (d.sel false).1 i
  letI : Fintype K := fk.fintype
  let e := Fintype.equivFin K
  choose a b ne seg using fun k : K => k.property.1.1
  refine ⟨_,fun j => a (e.symm j),fun j => b (e.symm j),fun j => ne _,fun j => ?_,?_⟩
  · exact (seg _).ge.trans (e.symm j).property.1.2.1
  · ext x
    constructor
    · rintro ⟨A,hA,hl,hx⟩
      let k : K := ⟨A,hA,hl⟩
      exact mem_iUnion.mpr ⟨e k,by simpa only [e.symm_apply_apply,←seg] using hx⟩
    · rintro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact ⟨(e.symm j).val,(e.symm j).property.1,(e.symm j).property.2,(seg _).ge hj⟩

def marks (d : System D) (m : Bool→Finset Plane) (t : Bool) : Set Plane :=
  (RegularPolygonJordan.Physical.sites (d.cuts t) : Set Plane) ∪ m t

abbrev Place := Fin 3 × Plane
def seed (d : System D) (m : Bool→Finset Plane) (s : Place) : Prop :=
  s.2∈frontier (D.pieces s.1) ∧ s.2∉kept d s.1 ∧ ∃ t,view D t s.1 s.2∈marks d m t

def step (d : System D) (a b : Place) : Prop :=
  a.1≠b.1 ∧ a.2∈frontier (D.pieces a.1) ∧ a.2∉kept d a.1 ∧
    b.2∈frontier (D.pieces b.1) ∧ b.2∉kept d b.1 ∧
    ∃ t,view D t a.1 a.2=view D t b.1 b.2

def bad (d : System D) (m : Bool→Finset Plane) (i : Fin 3) : Set Plane :=
  {x | ∃ s,seed d m s ∧ ReflTransGen (step d) s (i,x)}

theorem bad_on (d : System D) (m : Bool→Finset Plane) (i : Fin 3) :
    bad d m i⊆frontier (D.pieces i) := by
  rintro x ⟨s,hs,hr⟩
  have walk {z : Place} (w : ReflTransGen (step d) s z) : z.2∈frontier (D.pieces z.1) := by
    induction w with
    | refl => exact hs.1
    | tail _ s _ => exact s.2.2.2.1
  exact walk hr

theorem from_mark (d : System D) (m : Bool→Finset Plane) (t : Bool) (i : Fin 3)
    {x : Plane} (hx : x∈frontier (piece D t i)) (hm : x∈marks d m t)
    (hn : x∉view D t i '' kept d i) : x∈view D t i '' bad d m i := by
  obtain ⟨y,hy,rfl⟩ := (source_frontier (D := D) t i).ge hx
  exact ⟨y,⟨(i,y),⟨hy,fun h => hn ⟨_,h,rfl⟩,t,hm⟩,.refl⟩,rfl⟩

theorem upon_contact (d : System D) (m : Bool→Finset Plane) (t : Bool) (i j : Fin 3)
    {x : Plane} (hi : x∈frontier (piece D t i)) (hj : x∈frontier (piece D t j))
    (ni : x∉view D t i '' kept d i) (zi : x∈view D t i '' bad d m i) :
    x∈(view D t j '' kept d j) ∪ view D t j '' bad d m j := by
  classical
  by_cases ij : i=j
  · subst j; exact Or.inr zi
  by_cases fj : x∈view D t j '' kept d j
  · exact Or.inl fj
  obtain ⟨y,⟨s,hs,hy⟩,rfl⟩ := zi
  obtain ⟨z,hz,e⟩ := (source_frontier (D := D) t j).ge hj
  have oi := (((view D t i).injective.mem_set_image).mp ((source_frontier (D := D) t i).ge hi))
  refine Or.inr ⟨z,⟨s,hs,hy.tail ⟨ij,oi,fun q => ni ⟨_,q,rfl⟩,hz,fun q => fj ⟨_,q,e⟩,t,e.symm⟩⟩,e⟩

theorem ordinary (d : System D) (m : Bool→Finset Plane) (t : Bool) (i j : Fin 3)
    {x : Plane} (hi : x∈frontier (piece D t i)) (hj : x∈frontier (piece D t j))
    (unmarked : x∉marks d m t) (fi : x∈view D t i '' kept d i) :
    x∈view D t j '' kept d j := by
  by_cases same : i=j
  · exact same ▸ fi
  apply (placed_kept d t j x).mpr
  apply ((d.sel t).2.2 i j same x
    ((Alpha.jordanPieceTopology _ ((partition D t).jordan i)).1.isClosed.frontier_subset hi)
    ((Alpha.jordanPieceTopology _ ((partition D t).jordan j)).1.isClosed.frontier_subset hj)
    (fun hx => unmarked (Or.inl hx))).1.mp
  exact (placed_kept d t i x).mp fi

def MarkedRim (_D : Dissection X Y 3) (m : Bool→Finset Plane) : Prop :=
  ∀ t x,x∈frontier (RegularPolygonJordan.Dynamics.host X Y t)→∃ p∈m t,∃ q∈m t,p≠q ∧
    segment ℝ p q⊆frontier (RegularPolygonJordan.Dynamics.host X Y t) ∧ x∈segment ℝ p q

theorem rim_from_marks (d : System D) (m : Bool→Finset Plane) (hm : Retains d m) (rim : MarkedRim D m)
    (t : Bool) : frontier (RegularPolygonJordan.Dynamics.host X Y t) ⊆ ⋃ i,view D t i '' kept d i := by
  intro x hx
  obtain ⟨p,hp,q,hq,neq,hs,he⟩ := rim t x hx
  obtain ⟨i,A,hA,hL,ha,_⟩ := full_rim_side d t m hm neq hp hq hs he
  exact mem_iUnion.mpr ⟨i,(placed_kept d t i x).mpr ⟨A,hA,hL,ha⟩⟩

end RegularJordan.OutsideContact
#print axioms RegularJordan.OutsideContact.enumerate
#print axioms RegularJordan.OutsideContact.upon_contact
#print axioms RegularJordan.OutsideContact.ordinary
#print axioms RegularJordan.OutsideContact.rim_from_marks
