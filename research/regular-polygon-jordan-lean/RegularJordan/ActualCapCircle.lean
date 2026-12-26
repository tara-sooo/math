import RegularJordan.ActualCapRim
import audit.PhysicalCircle

/-! Adapter from the actual outgoing intervals of a pointed cap to the
position-sensitive dihedral numbering. No adjacency is chosen anew. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool} {x : Vertex0 d b}

theorem ports_length (A : PointedLayout d b x) : A.ports.length=A.vertices.length := by
  simpa only [List.length_map] using congrArg List.length A.sources

theorem ports_positive (A : PointedLayout d b x) : 0<A.ports.length := by
  rw [ports_length]
  exact List.length_pos_of_mem (A.all_vertices x)

def vertexNumbering (A : PointedLayout d b x) : Fin A.ports.length ≃ Vertex0 d b := by
  let f (j : Fin A.ports.length) := A.vertices.get (Fin.cast (ports_length A) j)
  apply Equiv.ofBijective f
  constructor
  · intro i j eq
    have h := A.once_vertices.injective_get eq
    have v := congrArg (fun j : Fin A.vertices.length => j.val) h
    exact Fin.ext v
  · intro v
    obtain ⟨i,h⟩ := List.mem_iff_get.mp (A.all_vertices v)
    exact ⟨Fin.cast (ports_length A).symm i,by simpa [f] using h⟩

theorem vertexNumbering_apply (A : PointedLayout d b x) (i : Fin A.ports.length) :
    vertexNumbering A i=A.vertices.get (Fin.cast (ports_length A) i) := rfl

private theorem get_at {α : Type*} {l s : List α} (eq : l=s) (i : ℕ) (hl : i<l.length) (hs : i<s.length) :
    l[i]'hl=s[i]'hs := by cases eq; rfl

theorem sourceAt (A : PointedLayout d b x) (i : Fin A.ports.length) :
    fromEnd (A.ports.get i)=vertexNumbering A i := by
  have h₁ : i.val < (A.ports.map fromEnd).length := by rw [List.length_map]; exact i.isLt
  have h₂ : i.val < A.vertices.length := (ports_length A) ▸ i.isLt
  have h : (A.ports.map fromEnd)[i.val]'h₁ = A.vertices[i.val]'h₂ := get_at A.sources i.val h₁ h₂
  rw [List.getElem_map] at h
  exact h

theorem targetAt (A : PointedLayout d b x) [NeZero A.ports.length] (i : Fin A.ports.length) :
    toEnd (A.ports.get i)=vertexNumbering A (CurvedJ3.AuditRim.succC i) := by
  have h₁ : i.val < (A.ports.map toEnd).length := by rw [List.length_map]; exact i.isLt
  have h₂ : i.val < (A.vertices.rotate 1).length := by rw [List.length_rotate,← ports_length A]; exact i.isLt
  have h : (A.ports.map toEnd)[i.val]'h₁ = (A.vertices.rotate 1)[i.val]'h₂ := get_at A.targets i.val h₁ h₂
  rw [List.getElem_map,List.getElem_rotate] at h
  refine h.trans ?_
  apply congrArg A.vertices.get
  apply Fin.ext
  exact congrArg (fun n => (i.val+1)%n) (ports_length A).symm

theorem physical_edge_ends (z : Port d b × Bool) :
    edgeKey z.1=Sym2.mk (fromEnd z) (toEnd z) := by
  obtain ⟨p,f⟩ := z
  cases f
  · rfl
  · exact Sym2.eq_swap

def circleOfPointed (A : PointedLayout d b x) [NeZero A.ports.length] :
    CurvedJ3.AuditRim.PhysicalCircle A.ports.length (edgeKey (d := d) (b := b)) where
  sites := vertexNumbering A
  ports := portNumbering A.toLayout
  flags i := by
    rw [numbered_get,physical_edge_ends,sourceAt,targetAt]

/-- The interval weight at a dihedrally chosen outgoing index still means
the very same numbered physical band, not just a band of equal weight. -/
theorem read_band (A : PointedLayout d b x) [NeZero A.ports.length] (r : Bool) (k : ℕ)
    (i : Fin A.ports.length) :
    (((circleOfPointed A).read r k).ports i).1.1 =
      (A.ports.get (CurvedJ3.AuditNamedCaps.intervalPerm r k i)).1.1.1 := by
  change (portNumbering A.toLayout _).1.1=_
  rw [numbered_get]

#print axioms circleOfPointed
#print axioms read_band
end RegularJordan.ActualSlots.Cap
