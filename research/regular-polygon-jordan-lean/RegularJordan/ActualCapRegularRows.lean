import RegularJordan.ActualCapRegular
import RegularJordan.ActualCapVertexGaps
import RegularJordan.ActualCapReading
import RegularJordan.ActualRegularChords

/-! # Integer cap rows with their original physical side lengths
The original side of each real port is unique. At either true regular
host and after *any genuine rereading*, the executable prefix-row sum is
exactly the Euclidean length of an original side. No equality of old
and new positions, and no synchronization of the two polygon frames,
is required. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open CurvedJ3.AuditRim CurvedJ3.AuditGap
open scoped Classical
local notation "nxt" => PolygonDissection.ProblemStatement.next
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

structure OriginalRows (d : System D) (b : Bool) (M : Finset Plane) (n : ℕ) (L : ℝ) where
  name : Port d b → Fin n
  onto : Surjective name
  flat : ∀ z w : Port d b, ∀ x : Vertex0 d b,
    x.1∈fullClosed z → x.1∈fullClosed w → x.1∉M → name z=name w
  mass : ∀ [Fintype (Port d b)] (i : Fin n),
    (∑ z : Port d b, if name z=i then bandLength z.1.1 else 0)=L

def regular_rows (c u : ℂ) {n : ℕ} (hu : u≠0) (hn : 3≤n) (M : Finset Plane)
    (rimEq : rim d b=frontier (RegularJordan.host c u n))
    (keep : ∀ i : Fin n, RegularJordan.vertex c u n i∈M)
    (ch : ∀ i : Fin n, SideChain d b (RegularJordan.vertex c u n i) (RegularJordan.vertex c u n (nxt i))) :
    OriginalRows d b M n (RegularJordan.UnitFrames.side u n) := by
  let p := RegularJordan.vertex c u n
  have cover : rim d b=⋃ i : Fin n,segment ℝ (p i) (p (nxt i)) := rimEq.trans (ActualRegularSides.rim_eq c hu hn)
  have ap (i j : Fin n) (ne : i≠j) :
      (segment ℝ (p i) (p (nxt i)) ∩ segment ℝ (p j) (p (nxt j))).Subsingleton :=
    ActualRegularSides.side_inter_subsingleton c hu hn ne
  refine ⟨originalSide ch cover ap,every_original ch cover ap,?_,?_⟩
  · intro z w x hz hw hf
    apply flat_same_original ch cover ap (corner:=(↑M : Set Plane)) _ z w hz hw hf
    rintro i j ne a ⟨hi,hj⟩
    rcases ActualRegularSides.common_endpoint c hu hn ne hi hj with rfl|rfl
    · exact keep i
    · exact keep (nxt i)
  · intro _ i
    have ne : p i≠p (nxt i) := (RegularJordan.vertex_injective c hu n).ne
      (PolygonDissection.SimplePolygonLocal.next_ne_self hn i).symm
    exact (true_side_mass ch cover ap i ne).trans (ActualRegularChords.side_length c u n i)

/-- Every original vertex is the genuine intervening corner of two
original sides in their forward cyclic order (also at the index wrap). -/
theorem original_next_surjective (n : ℕ) : Surjective (@PolygonDissection.ProblemStatement.next n) := by
  intro k
  have hn : 0<n := Nat.zero_lt_of_lt k.isLt
  by_cases z : k.val=0
  · let i : Fin n := ⟨n-1,by omega⟩
    refine ⟨i,Fin.ext ?_⟩
    change (n-1+1)%n=k.val
    rw [Nat.sub_add_cancel hn,Nat.mod_self,z]
  · let i : Fin n := ⟨k.val-1,by have := k.isLt; omega⟩
    refine ⟨i,Fin.ext ?_⟩
    change (k.val-1+1)%n=k.val
    rw [Nat.sub_add_cancel (by omega),Nat.mod_eq_of_lt k.isLt]

theorem regular_corner_star (c u : ℂ) {n : ℕ} (hu : u≠0) (hn : 3≤n)
    (full : (⋃ z : Port d b,fullClosed z)=rim d b)
    (ch : ∀ i : Fin n, SideChain d b (RegularJordan.vertex c u n i) (RegularJordan.vertex c u n (nxt i)))
    (k : Fin n) :
    ∃ i : Fin n, nxt i=k ∧
      let v:=(ch i).port (endCell (ch i))
      let w:=(ch k).port (startCell (ch k))
      v≠w ∧ ∀ z : Port d b,RegularJordan.vertex c u n k∈fullClosed z ↔ z=v ∨ z=w := by
  obtain ⟨i,rfl⟩ := original_next_surjective n k
  refine ⟨i,rfl,?_⟩
  have diff (j : Fin n) : RegularJordan.vertex c u n j≠RegularJordan.vertex c u n (nxt j) :=
    (RegularJordan.vertex_injective c hu n).ne (PolygonDissection.SimplePolygonLocal.next_ne_self hn j).symm
  exact genuine_corner_star full (diff i) (diff (nxt i)) (ch i) (ch (nxt i))
    (ActualRegularSides.side_inter_subsingleton c hu hn (PolygonDissection.SimplePolygonLocal.next_ne_self hn i).symm)

/-- Every actual flat refined point on a regular cap belongs to exactly
one original side. Within it both physical incident ports are the two
affinely consecutive cells. Corners that are also piece roots are not
mislabelled as flat. -/
theorem regular_flat_star (c u : ℂ) {n : ℕ} (hu : u≠0) (hn : 3≤n)
    (M : Finset Plane) (keep : ∀ j : Fin n,RegularJordan.vertex c u n j∈M)
    (rimEq : rim d b=frontier (RegularJordan.host c u n)) (C : Complete d)
    (ch : ∀ j : Fin n,SideChain d b (RegularJordan.vertex c u n j) (RegularJordan.vertex c u n (nxt j)))
    (x : Vertex0 d b) (flat : x.1∉M) :
    ∃ i : Fin n, (∀ h : Fin n,x.1∈segment ℝ (RegularJordan.vertex c u n h)
      (RegularJordan.vertex c u n (nxt h)) ↔ h=i) ∧
      ∃ k : Fin ((ch i).n+1), ∃ before after : Fin (ch i).n,
        before.succ=k ∧ after.castSucc=k ∧ (∀ t : Fin ((ch i).n+1),
          AffineMap.lineMap (RegularJordan.vertex c u n i) (RegularJordan.vertex c u n (nxt i))
            ((ch i).t t)=x.1 ↔ t=k) ∧
        (ch i).port before≠(ch i).port after ∧
        ∀ z : Port d b,x.1∈fullClosed z ↔ z=(ch i).port before ∨ z=(ch i).port after := by
  let p := RegularJordan.vertex c u n
  have rimX : x.1∈frontier (RegularJordan.host c u n) := rimEq.le x.2.1
  obtain ⟨i,hi⟩:=mem_iUnion.mp ((ActualRegularSides.rim_eq c hu hn).le rimX)
  have notV (j : Fin n) : x.1≠p j := fun e => flat (e.symm ▸ keep j)
  refine ⟨i,?_,genuine_flat_star (C b) (ch i)
    ((RegularJordan.vertex_injective c hu n).ne (PolygonDissection.SimplePolygonLocal.next_ne_self hn i).symm)
    hi x.2 (notV i) (notV (nxt i))⟩
  intro h
  constructor
  · intro hh
    by_contra ne
    exact (ActualRegularSides.common_endpoint c hu hn ne hh hi).elim (notV h) (notV (nxt h))
  · rintro rfl; exact hi

#print axioms regular_flat_star
#print axioms regular_corner_star

theorem OriginalRows.measured {m : Bool→Finset Plane} {n : ℕ} {L : ℝ}
    (U : OriginalRows d b (m b) n L) (names : List (Color d)) (C : Complete d)
    {a : List ℕ} (Q : RealReading d b a (realCode names C m b)) (start : tipStart a=true)
    (num : Nat.card (originalTips m d b)=n) (j : Fin (Rows.numberTips a)) :
    (∑ i : Fin a.length,if Rows.rowId a start i=j then bandLength (Q.ports i).1.1 else 0)=L := by
  classical
  letI : Fintype (Port d b) := Fintype.ofFinite _
  let s (i : Fin a.length) := U.name (Q.ports i)
  apply Rows.measured_rows a start s (U.onto.comp Q.ports.surjective)
    (by simpa only [Fintype.card_fin] using (number_real_tips names C m Q).trans num)
    (flat_from_geometry names C m Q U.name U.flat)
  intro k
  exact (Equiv.sum_comp Q.ports (fun z => if U.name z=k then bandLength z.1.1 else 0)).trans (U.mass k)

section
variable {c u e v : ℂ} {m n : ℕ}
variable {E : Dissection (RegularJordan.host c u m) (RegularJordan.host e v n) 3} {s : System E}

def RegularCaps.rows (R : RegularCaps c u e v m n s) (hu : u≠0) (hv : v≠0) (hm : 3 ≤ m) (hn : 3≤n) :
    (b : Bool) → OriginalRows s b (regularMarks c u e v m n b) (if b then n else m)
      (if b then RegularJordan.UnitFrames.side v n else RegularJordan.UnitFrames.side u m)
  | false => regular_rows c u hu hm _ rfl (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) R.source
  | true => regular_rows e v hv hn _ rfl (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) R.target

theorem RegularCaps.measured_rows (R : RegularCaps c u e v m n s) (hu : u≠0) (hv : v≠0) (hm : 3 ≤ m) (hn : 3≤n)
    (b : Bool) (names : List (Color s)) {a : List ℕ}
    (Q : RealReading s b a (realCode names R.cover (regularMarks c u e v m n) b)) (tip₀ : tipStart a=true)
    (j : Fin (Rows.numberTips a)) :
    (∑ i : Fin a.length,if Rows.rowId a tip₀ i=j then bandLength (Q.ports i).1.1 else 0)=
      if b then RegularJordan.UnitFrames.side v n else RegularJordan.UnitFrames.side u m :=
  (R.rows hu hv hm hn b).measured names R.cover Q tip₀
    (counts_regular_tips c u e v hu hv m n s R.retained b (ActualRegularSides.marked_sides c u e v hu hv hm hn s b)) j

end
#print axioms regular_rows
#print axioms OriginalRows.measured
#print axioms RegularCaps.measured_rows
end RegularJordan.ActualSlots.Cap
