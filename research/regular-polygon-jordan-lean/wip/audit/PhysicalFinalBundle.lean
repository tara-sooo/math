import RegularJordan.ActualRows
import RegularJordan.ActualCapNoCross
import audit.PhysicalTableSigns
import audit.PhysicalNames
import RegularJordan.ActualCapRegular
import audit.PhysicalGapBundle
import audit.PhysicalMetric
import RegularJordan.ActualCapRegularRows
import RegularJordan.HostScale
import RegularJordan.ActualHorizontalOneBoundary

-- Contents: audit.PhysicalActualRows
/-! Align each actual component's row with the very same labelled rim
vertices and obtain its chi-one flag without a second resource census. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap.GapLedger
open Set CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics HLevel
open CurvedJ3 CurvedJ3.CellLedger CurvedJ3.AuditPort
open CurvedJ3.AuditActualTable
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

def originalShape (m : Bool→Finset Plane) (x : Color d) : Shape :=
  printed (shape (Accounting.row m x.out))

theorem true_row_count (C : Complete d) (A : ∀ b,Layout d b) (m : Bool→Finset Plane)
    (x : Color d) (b : Bool) :
    tipCount x.out b m=(tagged C A m b).count (x,true) := by
  have h:=tagged_true_count C A m x.out b
  rw [show component x.out=x from Quotient.out_eq x] at h
  exact h.symm

theorem flat_row_count (C : Complete d) (A : ∀ b,Layout d b) (m : Bool→Finset Plane)
    (keep : Retains d m) (sides : ∀ b,Sides d m b)
    (ext : ∀ b x,x∈m b→x∈(Dynamics.host X Y b).extremePoints ℝ)
    (x : Color d) (b : Bool) : flatCount x.out b m=(tagged C A m b).count (x,false) := by
  have s:=count_shades C A x.out b
  rw [show component x.out=x from Quotient.out_eq x,tagged_gap_count C A m b x,
    gap_count_of_tips x.out b keep (sides b) (ext b),true_row_count C A m x b] at s
  omega

theorem chi_one_for_table {s t : Nat} {T : List Cell} (m : Bool→Finset Plane)
    (keep : Retains d m) (sides : ∀ b,Sides d m b)
    (ext : ∀ b x,x∈m b→x∈(Dynamics.host X Y b).extremePoints ℝ)
    (table : T∈candidateLedgers s t) (perm : ((Accounting.rows d m).map shape).Perm (T.map shape))
    (x : Color d) (h : (originalShape m x).negative=false) (extra : Bool→Finset Plane) :
    residualChi x.out extra=1 := by
  have mem : Accounting.row m x.out∈Accounting.rows d m :=
    List.mem_map.mpr ⟨x,by simp [Accounting.labels],rfl⟩
  have u:=nonnegative_of_matching_table table perm mem h
  change tipCount x.out false m+tipCount x.out true m+
    (flatCount x.out false m+flatCount x.out true m)=units x.out false+units x.out true+2 at u
  have e:=local_ledger_euler x.out keep sides ext extra
  omega

#print axioms true_row_count
#print axioms flat_row_count
#print axioms chi_one_for_table
end RegularJordan.ActualSlots.Cap.GapLedger

-- Contents: audit.PhysicalOriginalNames
/-! The original marks, both real layouts, and the weak signature from
the already fixed material component set determine both canonical words. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap.GapLedger
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open CurvedJ3 CurvedJ3.AuditPort CurvedJ3.AuditNamedCaps CurvedJ3.CellLedger
open CurvedJ3.AuditActualTable
open scoped Classical
variable {c u e v : ℂ} {m n : Nat} {D : Dissection (RegularJordan.host c u m) (RegularJordan.host e v n) 3}
variable {d : System D}

theorem words_for_original (R : RegularCaps c u e v m n d) (hu : u≠0) (hv : v≠0)
    (hm : 3≤m) (hn : 3≤n) {T : List Cell}
    (perm : ((Accounting.rows d (regularMarks c u e v m n)).map shape).Perm (T.map shape)) :
    let marks:=regularMarks c u e v m n
    let raw := tagged R.cover R.layout marks
    Nonempty (NamedPair (namedComponents d) (raw false) (raw true) (originalShape marks) (printedTable T)) := by
  intro marks raw
  let C:=R.cover
  have sides:=RegularJordan.ActualRegularSides.marked_sides c u e v hu hv hm hn d
  have sort : ((namedComponents d).map (originalShape marks)).Perm (printedTable T) := by
    simpa [printedTable,Accounting.rows,Accounting.labels,namedComponents,List.map_map,
      Function.comp_def,originalShape,marks] using perm.map printed
  apply names_from_physical_counts _ _ _ _ sort (Finset.nodup_toList _)
    (fun _ _=>Finset.mem_toList.mpr (Finset.mem_univ _)) (fun _ _=>Finset.mem_toList.mpr (Finset.mem_univ _))
  · exact fun x _=>true_row_count C R.layout marks x false
  · exact fun x _=>true_row_count C R.layout marks x true
  · intro x _
    exact congrArg₂ (·+·)
      (flat_row_count C R.layout marks R.retained sides (regular_extreme c u e v m n) x false)
      (flat_row_count C R.layout marks R.retained sides (regular_extreme c u e v m n) x true)
  · exact R.starts_at_tip false
  · exact R.starts_at_tip true

#print axioms words_for_original
end RegularJordan.ActualSlots.Cap.GapLedger

-- Contents: audit.PhysicalFiniteCase
/-! The conditional point of assembly takes the actual nonnegative
component gap path supplied by chi-one, not numerical layout, length,
port, or word conditions. Every real datum refers to the same R and d. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap.GapLedger
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function Relation
open CurvedJ3 CurvedJ3.AuditGap CurvedJ3.AuditPort CurvedJ3.AuditNamedCaps
open CurvedJ3.AuditRim CurvedJ3.CellLedger CurvedJ3.PairedCaps
open CurvedJ3.AuditActualTable
open scoped Classical
variable {c u e v : ℂ} {m n : Nat} {D : Dissection (RegularJordan.host c u m) (RegularJordan.host e v n) 3}
variable {d : System D}

theorem table_case (R : RegularCaps c u e v m n d) (hu : u≠0) (hv : v≠0)
    (hm : 3≤m) (hn : 3≤n) (area : RegularJordan.EqualPositiveArea (RegularJordan.host c u m) (RegularJordan.host e v n))
    {T : List Cell} (ex : Exceptional m n 4) (table : T∈candidateLedgers m n)
    (perm : ((Accounting.rows d (regularMarks c u e v m n)).map shape).Perm (T.map shape))
    (bd : ∀ x y : Genuine d,color x=color y → (originalShape (regularMarks c u e v m n) (color x)).negative=false →
      EqvGen (Disk.realStep trueEnd) x y) : False := by
  let marks := regularMarks c u e v m n
  let f:=originalShape (d:=d) marks
  let raw:=tagged R.cover R.layout marks
  let sh:=printedTable T
  let N:=Classical.choice (words_for_original R hu hv hm hn perm)
  let ys:=N.ns.map (siteOcc (raw false) (raw true) f)
  have sides:=RegularJordan.ActualRegularSides.marked_sides c u e v hu hv hm hn d
  have port:=named_guard R.retained sides R.cover R.layout f N.ns N.perm bd
  have shapeCases : (sh∈AuditGap.table34 ∧ m=3 ∧ n=4) ∨
      (sh∈AuditPort.table36 ∧ m=3 ∧ n=6) ∨ (sh∈AuditPort.table46 ∧ m=4 ∧ n=6) := by
    rcases ex.2 with ⟨am,an⟩|⟨am,an⟩|⟨am,an⟩
    · apply Or.inl; refine ⟨?_,am,an⟩
      rw [←exact34]
      exact List.mem_map.mpr ⟨T,by simpa [candidateLedgers,am,an] using table,rfl⟩
    · apply Or.inr ∘ Or.inl; refine ⟨?_,am,an⟩
      rw [←exact36]
      exact List.mem_map.mpr ⟨T,by simpa [candidateLedgers,am,an] using table,rfl⟩
    · apply Or.inr ∘ Or.inr; refine ⟨?_,am,an⟩
      rw [←exact46]
      exact List.mem_map.mpr ⟨T,by simpa [candidateLedgers,am,an] using table,rfl⟩
  have small : (sh∈AuditGap.table34 ∧ m=3 ∧ n=4) ∨ (sh∈AuditPort.table36 ∧ m=3 ∧ n=6) := by
    rcases shapeCases with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (no_port_46 h.1 N.alloc (Rows.real_cross_bound port) port)
  obtain ⟨S⟩:=reading_tagged R.cover R.start R.tour marks N.ns N.physicalS
  obtain ⟨Q⟩:=reading_tagged R.cover R.start R.tour marks N.ns N.physicalT
  have all (x : Color d) : x∈N.ns := N.perm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ x))
  obtain ⟨walks,colors⟩:=diagram R.cover marks N.ns f all N.ordered N.alloc S Q N.sCount N.tCount bd 3
  have three : Rows.numberTips N.a=3 :=
    (number_real_tips N.ns R.cover marks S).trans
      ((counts_regular_tips c u e v hu hv m n d R.retained false (sides false)).trans
      (small.elim (fun h=>h.2.1) (fun h=>h.2.1)))
  have scales : (sh∈AuditGap.table34 ∧ RegularJordan.UnitFrames.side v n<RegularJordan.UnitFrames.side u m ∧
      RegularJordan.UnitFrames.side u m<2*RegularJordan.UnitFrames.side v n) ∨
      (sh∈AuditPort.table36 ∧ 2*RegularJordan.UnitFrames.side v n<RegularJordan.UnitFrames.side u m) := by
    rcases small with ⟨ht,am,an⟩|⟨ht,am,an⟩
    · apply Or.inl; refine ⟨ht,?_⟩
      rw [am,an] at area ⊢
      exact RegularJordan.UnitFrames.from_actual_34 c u e v hu hv area
    · apply Or.inr; refine ⟨ht,?_⟩
      rw [am,an] at area ⊢
      exact RegularJordan.UnitFrames.from_actual_36 c u e v hu hv area
  exact measured_triangle N.sWord N.tWord N.canonS N.canonT N.alloc CapPort.tag S.ports Q.ports
    (bandList d) (bands_nd d) band_in_list bandLength bandLength_pos _ _
    (RegularJordan.UnitFrames.side_pos hv hn).le three
    (R.measured_rows hu hv hm hn false N.ns S (Rows.tipStart_of_capWord N.sWord))
    (R.measured_rows hu hv hm hn true N.ns Q (Rows.tipStart_of_capWord N.tWord))
    scales N.sSize N.tSize (numbered_guard R.retained sides R.cover R.layout f N.ns N.perm S.ports Q.ports bd)
    walks colors

#print axioms table_case
end RegularJordan.ActualSlots.Cap.GapLedger

-- Contents: audit.PhysicalFiniteFinal
/-! The original regular hosts, the already chosen marked system and
its weak angle congruences leave no negative Euler component. No row,
path, target bound, color identification, or matching is assumed. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots
open Set CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Relation
open CurvedJ3 CurvedJ3.CellLedger CurvedJ3.AuditRim Cap Cap.GapLedger HLevel
open scoped Classical
variable {c u e v : ℂ} {m n : Nat}
variable {D : Dissection (RegularJordan.host c u m) (RegularJordan.host e v n) 3} {d : System D}

theorem physical_finite_final (R : Cap.RegularCaps c u e v m n d) (hu : u≠0) (hv : v≠0)
    (hm : 3≤m) (hmn : m<n) (area : RegularJordan.EqualPositiveArea (RegularJordan.host c u m) (RegularJordan.host e v n))
    (angle : ∀ p : Pieces d,WeakAngle m n (Accounting.row (Cap.regularMarks c u e v m n) p))
    (neg : ∃ x : Accounting.Component d,HLevel.residualChi x.out (fun _=>∅)<0) : False := by
  let M:=Cap.regularMarks c u e v m n
  let extra : Bool→Finset Plane:=fun _=>∅
  have hn:=hm.trans hmn.le
  have sides:=RegularJordan.ActualRegularSides.marked_sides c u e v hu hv hm hn d
  have ext:=Cap.regular_extreme c u e v m n
  obtain ⟨ex,T,table,perm⟩:=Accounting.classify R.retained sides ext hm hmn
    (RegularJordan.ActualRegularSides.marks_rim c u e v d)
    (Accounting.regular_marks_card c u e v hu hv false)
    (Accounting.regular_marks_card c u e v hu hv true) extra angle neg
  apply table_case R hu hv hm hn area ex table perm
  rintro ⟨b,g⟩ ⟨t,h⟩ same disk
  let x:=Cap.gapColor g
  have atg : Cap.InComponent x.out g := (Cap.inComponent_color x.out g).mpr (Quotient.out_eq x)
  have ath : Cap.InComponent x.out h := (Cap.inComponent_color x.out h).mpr ((Quotient.out_eq x).trans same)
  have one := chi_one_for_table M R.retained sides ext table perm x disk extra
  exact HLevel.one_boundary_of_euler x.out extra R.retained sides one ⟨g,atg⟩ ⟨h,ath⟩

#print axioms physical_finite_final
end RegularJordan.ActualSlots
