import CurvedJ3.PortFromRims
import CurvedJ3.CapCover
import CurvedJ3.LedgerToPort
import CurvedJ3.LedgerToPort36

/-!
# Tagged gap geometry to the virtual-ledger finite obstructions

The gap data records (component color, is an original tip), independently on
the two cyclic rims. An arbitrary ordering of the physical complement list is
allowed. The finite sinks do not receive a guessed allocation or a guessed
port predicate as an input.
-/
namespace CurvedJ3.RimAssembly
open CellLedger PairedCaps AuditPort Set

abbrev Gap (α : Type*) := α × Bool

def colors {α : Type*} (g : List (Gap α)) := g.map Prod.fst
def tips {α : Type*} (g : List (Gap α)) := (g.filter Prod.snd).map Prod.fst
def flats {α : Type*} (g : List (Gap α)) := (g.filter (fun p => !p.2)).map Prod.fst

def bad {α : Type*} (row : α→Cell) (i : α) : Bool :=
  decide (BoundaryCount (row i)<Resource (row i))

def Counts {α : Type*} [DecidableEq α] (S T : List (Gap α)) (row : α→Cell) (i : α) : Prop :=
  (row i).r=gapCount i (tips S) ∧ (row i).v=gapCount i (tips T) ∧
  (row i).w=gapCount i (flats S)+gapCount i (flats T)

private theorem split_counts {α : Type*} [DecidableEq α] (i : α) (g : List (Gap α)) :
    gapCount i (colors g)=gapCount i (tips g)+gapCount i (flats g) := by
  induction g with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a,t⟩ := p
    cases t <;> by_cases e:a=i <;>
      simp [colors,tips,flats,gapCount,List.countP_cons,Function.comp_def,e] at * <;> omega

private theorem tip_mem {α : Type*} {i : α} {g : List (Gap α)} (h : i∈tips g) :
    i∈colors g := by
  obtain ⟨p,hp,he⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨p,(List.mem_filter.mp hp).1,he⟩

private theorem tip_le {α : Type*} (g : List (Gap α)) : (tips g).length≤(colors g).length := by
  simp [tips,colors,List.length_filter_le]

private theorem actual_allocation {α : Type*} [DecidableEq α] (S T : List (Gap α))
    (cs : List α) (row : α→Cell) (hcnt : ∀ i∈cs, Counts S T row i) :
    List.Forall₂ (fun x y => ∃ u≤x.w, AuditPort.split x u=y)
      (auditShapes (cs.map row)) (cs.map (occupy (colors S) (colors T) (bad row))) := by
  induction cs with
  | nil => exact List.Forall₂.nil
  | cons i cs ih =>
    apply List.Forall₂.cons
    · obtain ⟨hr,hv,hw⟩ := hcnt i (by simp)
      have es := split_counts i S
      have et := split_counts i T
      refine ⟨gapCount i (flats S),?_,?_⟩
      · change _≤(row i).w; omega
      · change ⟨(row i).r+gapCount i (flats S),(row i).v+((row i).w-gapCount i (flats S)),
            bad row i⟩ = (⟨gapCount i (colors S),gapCount i (colors T),bad row i⟩ : Occupancy)
        congr 1 <;> omega
    · exact ih (fun j hj => hcnt j (by simp [hj]))

/-- Genuine closed cover of the connected assembled surface in the zero
cross-band case. The two contact maps say exactly that each boundary circuit
on a cap contains a refined gap of that tag. No conclusion about a mixed
color or the unique negative region is stipulated. -/
structure SplitCapCover (X α : Type*) [TopologicalSpace X] (S T : List α) where
  region : Set X
  left : Set X
  right : Set X
  component : α→Set X
  connected : IsPreconnected region
  closedLeft : IsClosed left
  closedRight : IsClosed right
  nonemptyLeft : (region∩left).Nonempty
  nonemptyRight : (region∩right).Nonempty
  separate : Disjoint left right
  closedBlocks : ∀ a, IsClosed (component a)
  cover : region ⊆ (left∪right) ∪ ⋃ a, component a
  boundary_inter : ∀ ⦃a b⦄, a≠b → component a∩component b ⊆ left∪right
  leftGap : ∀ a, (component a∩left).Nonempty → a∈S
  rightGap : ∀ a, (component a∩right).Nonempty → a∈T

theorem SplitCapCover.mixed {X α : Type*} [TopologicalSpace X] [Finite α] {S T : List α}
    (h : SplitCapCover X α S T) : ∃ a∈S, a∈T := by
  obtain ⟨i,hl,hr⟩ := CapCover.bridge_of_closed_cover h.connected h.closedLeft h.closedRight
    h.nonemptyLeft h.nonemptyRight h.separate h.closedBlocks h.cover h.boundary_inter
  exact ⟨i,h.leftGap i hl,h.rightGap i hr⟩

/-- Common physical-to-port adapter. `L` need not be in color order.
The exact integer geometry still has to produce the weak ledger and the
band-and-cap data; the finite solver's port predicates are *outputs*. -/
theorem physical_ports {X α : Type*} [TopologicalSpace X] [Finite α] [DecidableEq α]
    (S T : List (Gap α)) (cs : List α) (row : α→Cell) (L : List Cell)
    (hperm : L.Perm (cs.map row)) (hcs : cs.Nodup)
    (hcS : ∀ a∈colors S, a∈cs) (hcT : ∀ a∈colors T, a∈cs)
    (hcnt : ∀ i∈cs, Counts S T row i)
    (nS : 2≤(tips S).length) (nT : 2≤(tips T).length)
    {P : List (Occ α × Occ α)} (hm : Matches (colors S) (colors T) P)
    (walks : ∀ a∈cs, a∈colors S → a∈colors T → bad row a=false →
      Relation.ReflTransGen (ColorStep P a) true false)
    (noCross : crossNumber P=0 → Nonempty (SplitCapCover X α (colors S) (colors T))) :
    ∃ ys : List Occupancy,
      List.Forall₂ (fun x y => ∃ u≤x.w, AuditPort.split x u=y) (auditShapes L) ys ∧
      source ys=(colors S).length ∧ target ys=(colors T).length ∧
      crossNumber P≤min (source ys) (target ys) ∧ portTest ys (crossNumber P)=true := by
  let Z := cs.map (occupy (colors S) (colors T) (bad row))
  have ns := Nat.le_trans nS (tip_le S)
  have nt := Nat.le_trans nT (tip_le T)
  have ip : (auditShapes L).Perm (auditShapes (cs.map row)) := (hperm.map shape).map toAuditShape
  have hz : List.Forall₂ (fun x y => ∃ u≤x.w, AuditPort.split x u=y)
       (auditShapes (cs.map row)) Z := actual_allocation S T cs row hcnt
  obtain ⟨Y,hy,yz⟩ := List.perm_comp_forall₂ ip hz
  obtain ⟨sz,tz⟩ := occupancy_totals (colors S) (colors T) cs (bad row) hcs hcS hcT
  have sy : source Y=(colors S).length := (yz.map Occupancy.s).sum_nat.trans sz
  have ty : target Y=(colors T).length := (yz.map Occupancy.t).sum_nat.trans tz
  have ptest := portTest_of_matching (colors S) (colors T) cs (bad row) hm hcs hcS hcT ns nt walks
    (fun h => (noCross h).elim (fun d => d.mixed))
  have curb {d l : ℕ} (h:d≤l) : capBound d l≤l := by unfold capBound; split_ifs <;> omega
  obtain ⟨_,_,bs,bt⟩ := cross_parity_and_bounds hm
  have ds : (((colors S).map (marked (colors S) (colors T))).countP id)≤(colors S).length := by
    simpa using (List.countP_le_length (p:=id) (l:=(colors S).map (marked (colors S) (colors T))))
  have dt : (((colors T).map (marked (colors S) (colors T))).countP id)≤(colors T).length := by
    simpa using (List.countP_le_length (p:=id) (l:=(colors T).map (marked (colors S) (colors T))))
  refine ⟨Y,hy,sy,ty,?_,?_⟩
  · rw [sy,ty]; exact Nat.le_min.mpr ⟨Nat.le_trans bs (curb ds),Nat.le_trans bt (curb dt)⟩
  · rw [portTest_perm yz]; exact ptest

/-- The two sums of tips in the ledger are not an extra host assumption:
they are the literal lengths of the two lists of original tip occurrences. -/
theorem physical_tip_totals {α : Type*} [DecidableEq α] (S T : List (Gap α))
    (cs : List α) (row : α→Cell) (L : List Cell) (hperm : L.Perm (cs.map row))
    (hcs : cs.Nodup) (hcS : ∀ a∈colors S, a∈cs) (hcT : ∀ a∈colors T, a∈cs)
    (hcnt : ∀ i∈cs, Counts S T row i) :
    total Cell.r L=(tips S).length ∧ total Cell.v L=(tips T).length := by
  have hr : (cs.map (Cell.r ∘ row)) = cs.map (fun i => gapCount i (tips S)) :=
    List.map_congr_left (fun i hi => (hcnt i hi).1)
  have hv : (cs.map (Cell.v ∘ row)) = cs.map (fun i => gapCount i (tips T)) :=
    List.map_congr_left (fun i hi => (hcnt i hi).2.1)
  constructor
  · have e := (hperm.map Cell.r).sum_nat
    rw [List.map_map,hr] at e
    exact e.trans (sum_gapCounts hcs (tips S) (fun i hi => hcS i (tip_mem hi)))
  · have e := (hperm.map Cell.v).sum_nat
    rw [List.map_map,hv] at e
    exact e.trans (sum_gapCounts hcs (tips T) (fun i hi => hcT i (tip_mem hi)))

/-- Square--hexagon negative topology is impossible given actual tagged
rim counts and the cap matching and connectivity data. There is no supplied
flat allocation, no portTest premise, and no side-length comparison. -/
theorem no_square_hex_negative_of_tagged_rims {X α : Type*} [TopologicalSpace X] [Finite α]
    [DecidableEq α] (S T : List (Gap α)) (cs : List α) (row : α→Cell) (L : List Cell)
    (horder : L.Perm (cs.map row)) (hcs : cs.Nodup) (hcS : ∀ a∈colors S, a∈cs)
    (hcT : ∀ a∈colors T, a∈cs) (hcnt : ∀ i∈cs, Counts S T row i)
    (ns : (tips S).length=4) (nt : (tips T).length=6)
    (hv : ∀ a∈L, WeakValid 4 6 a) (hs : total Cell.p L + total Cell.q L=4+4)
    {P : List (Occ α × Occ α)} (hm : Matches (colors S) (colors T) P)
    (walks : ∀ a∈cs, a∈colors S → a∈colors T → bad row a=false →
      Relation.ReflTransGen (ColorStep P a) true false)
    (hc : crossNumber P=0 → Nonempty (SplitCapCover X α (colors S) (colors T))) :
    ¬ ∃ a∈L, Negative a := by
  intro hneg
  obtain ⟨rr,vv⟩ := physical_tip_totals S T cs row L horder hcs hcS hcT hcnt
  obtain ⟨ys,ha,_,_,hn,hp⟩ := physical_ports S T cs row L horder hcs hcS hcT hcnt
    (by omega) (by omega) hm walks hc
  exact no_square_hex_negative_using_ports L hv (rr.trans ns) (vv.trans nt) hs hneg ha hn hp

end CurvedJ3.RimAssembly
