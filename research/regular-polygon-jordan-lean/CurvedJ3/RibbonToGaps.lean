import CurvedJ3.RibbonWalk
import CurvedJ3.RibbonMarks
import CurvedJ3.GapLeafDisk
import CurvedJ3.PairedCaps

/-! A chart covers only true rim occurrences of one component. It need not
label every auxiliary flag inserted in its local star/band subdivision.
The single-run condition is precisely the geometric first-return check;
connectivity between arbitrary occurrences is proved, not chart input. -/
namespace CurvedJ3.RibbonToGaps
open RibbonCut RibbonIncidence RibbonTree RibbonWalk RibbonMarks
open AuditGap GapMachine GapMasks GapLeafDisk PairedCaps

structure Chart (I : Type*) (E : I → I → Prop) where
  F : Type
  B : Type
  V : Type
  finF : Finite F
  finB : Finite B
  finV : Finite V
  diagram : Diagram F B V
  flip : B → Bool
  localCycles : LocalCycles diagram
  connected : (incidence diagram).Connected
  euler : Nat.card B+1=Nat.card V
  mark : F → Option I
  transition : ∀ {u v i j}, Run (Step diagram flip) (fun f => mark f=none) u v →
    mark u=some i → mark v=some j → i=j ∨ E i j

def Chart.covers {I E} (C : Chart I E) (i : I) := ∃ f, C.mark f=some i

theorem Chart.trace {I E} (C : Chart I E) {i j} (hi : C.covers i) (hj : C.covers j) :
    Relation.ReflTransGen E i j := by
  letI := C.finF; letI := C.finB; letI := C.finV
  letI := Fintype.ofFinite C.F; letI := Fintype.ofFinite C.B
  obtain ⟨x,hx⟩ := hi; obtain ⟨y,hy⟩ := hj
  exact compress C.mark C.transition
    (actual_boundary_path C.diagram C.flip C.localCycles C.connected C.euler x y) hx hy

/-- The abstract walks needed by the numerical disk test now follow from
actual cyclic disks and locally matched ribbon sides of each active color. -/
theorem diskWalks_of_charts (L : Layout) (ps : List (Nat×Nat))
    (total : ∀ h, L.sizes[h]?.getD 0=(GapLeafDisk.occurrences L h).length)
    (charts : ∀ h, (∃ i, i<L.k ∧ col L i=h) → L.neg[h]?.getD false=false →
      ∃ C : Chart Nat (fun x y => ∃ p∈ps, allowed L p x y), ∀ i, i<L.k → col L i=h → C.covers i) :
    DiskWalks L ps := by
  refine ⟨total,?_⟩
  intro i j hi hj h hn
  obtain ⟨C,hC⟩ := charts (col L i) ⟨i,hi,rfl⟩ hn
  exact C.trace (hC i hi rfl) (hC j hj h.symm)

/-- The same chart construction supplies the cap-to-cap walk used by the
4×6 port obstruction, without any metric input. -/
theorem cap_path {α : Type*} [DecidableEq α] {ps : List (Occ α × Occ α)} {a : α}
    (C : Chart Bool (ColorStep ps a)) (left : C.covers true) (right : C.covers false) :
    Relation.ReflTransGen (ColorStep ps a) true false := C.trace left right

end CurvedJ3.RibbonToGaps
