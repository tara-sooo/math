import RegularJordan.ActualCapVertexGaps
import audit.PhysicalDiskFlags
import CurvedJ3.PairedCaps
import audit.PhysicalDiskColors
import audit.PhysicalDisk
import audit.PhysicalNames
import RegularJordan.ActualCapReading
import RegularJordan.ActualCapNoCross
import CurvedJ3.GapCensusGuard

-- Contents: audit.PhysicalGapSites
/-! Read the genuine residual cap gaps themselves as numbered vertices.
Thus the disk proof uses the transitive/symmetric closure of the true
band-side relation, unchanged, and never needs a choice of an oriented
ribbon circuit or a matching of equal-colored endpoints. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap.GapLedger
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open CurvedJ3.AuditRim CurvedJ3.AuditRim.Disk
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

abbrev Genuine (d : System D) := Σ b : Bool, Gap0 d b

def splitBool (F : Bool→Type*) : (Σ b,F b) ≃ F false ⊕ F true where
  toFun | ⟨false,x⟩ => .inl x | ⟨true,x⟩ => .inr x
  invFun | .inl x => ⟨false,x⟩ | .inr x => ⟨true,x⟩
  left_inv := by rintro ⟨b,x⟩; cases b <;> rfl
  right_inv := by intro x; cases x <;> rfl

def toSites (C : Complete d) : Genuine d ≃ Vertex0 d false ⊕ Vertex0 d true :=
  (splitBool (Gap0 d)).trans
    (Equiv.sumCongr (vertexToGap (C false)).symm (vertexToGap (C true)).symm)

def wingSite {b : Bool} (z : Port d b) (e : Bool) : Vertex0 d b :=
  ⟨center (z,e),center_refined (z,e)⟩

def trueEnd (v : CapPort.End d) (e : Bool) : Genuine d :=
  ⟨CapPort.tag v,neighboringGap v e⟩

theorem wing_ends {b : Bool} (z : Port d b) : Sym2.mk (wingSite z false) (wingSite z true)=edgeKey z := rfl

private theorem trueEnd_on {b : Bool} (z : Port d b) (e : Bool) :
  trueEnd z.1 e=Sigma.mk b (adjacent (z,e)) := by
  obtain ⟨v,h⟩:=z; subst b; rfl

theorem same_numbered_ends (C : Complete d) (z : CapPort.End d) (e : Bool) :
    toSites C (trueEnd z e)=endAt CapPort.tag wingSite wingSite z e := by
  cases h : CapPort.tag z
  · let p : Port d false := ⟨z,h⟩
    rw [show trueEnd z e=Sigma.mk false (adjacent (p,e)) from trueEnd_on p e]
    have eq := (vertexToGap (C false)).symm_apply_eq.mpr (vertexToGap_center (C false) (p,e)).symm
    change Sum.inl ((vertexToGap (C false)).symm (adjacent (p,e)))=_
    rw [eq]; simp [endAt,capSplit,h,p,wingSite]
  · let p : Port d true := ⟨z,h⟩
    rw [show trueEnd z e=Sigma.mk true (adjacent (p,e)) from trueEnd_on p e]
    have eq := (vertexToGap (C true)).symm_apply_eq.mpr (vertexToGap_center (C true) (p,e)).symm
    change Sum.inr ((vertexToGap (C true)).symm (adjacent (p,e)))=_
    rw [eq]; simp [endAt,capSplit,h,p,wingSite]

def color (x : Genuine d) : Color d := gapColor x.2

theorem across (B : Band d) (e : Bool) :
    color (trueEnd (B,false) e)=color (trueEnd (B,true) e) := band_side_color B e

theorem color_at_site (C : Complete d) (x : Genuine d) :
    Sum.elim (vertexColor (C false)) (vertexColor (C true)) (toSites C x)=color x := by
  obtain ⟨b,g⟩:=x
  cases b <;> change gapColor (vertexGap _ ((vertexToGap _).symm g))=gapColor g <;>
    exact congrArg gapColor ((vertexToGap _).apply_symm_apply _)

#print axioms same_numbered_ends
#print axioms across
#print axioms color_at_site
end RegularJordan.ActualSlots.Cap.GapLedger

-- Contents: audit.PhysicalGapColorStep
/-! Project the true uncut gap-boundary path to the two cap tags.
This supplies the mixed-disk condition of physical_portTest_named
using the very same chi-one certificate as the stronger disk-walk test. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap.GapLedger
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function Relation
open CurvedJ3.PairedCaps CurvedJ3.AuditRim.Disk
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

private theorem single (C : Complete d) (A : ∀ b,Layout d b) (B : Band d) (e : Bool) :
    let c := color (trueEnd (B,false) e)
    ColorStep (pairs C A) c (!(CapPort.tag (B,false))) (!(CapPort.tag (B,true))) ∧
    ColorStep (pairs C A) c (!(CapPort.tag (B,true))) (!(CapPort.tag (B,false))) := by
  intro c
  let P:=readingPair C A B
  have mem : P∈pairs C A := List.mem_map.mpr ⟨B,band_in_list B,rfl⟩
  have seen : P.1.fst=c ∨ P.1.snd=c := by
    have q:=reading_sides C A (B,false)
    change ((P.1.fst=gapColor (neighboringGap (B,false) false) ∧
      P.1.snd=gapColor (neighboringGap (B,false) true)) ∨
      (P.1.fst=gapColor (neighboringGap (B,false) true) ∧
      P.1.snd=gapColor (neighboringGap (B,false) false))) at q
    cases e <;> dsimp only [c,trueEnd,color] <;> tauto
  have positive : 0<(if P.1.fst=c then 1 else 0)+(if P.1.snd=c then 1 else 0) := by
    rcases seen with h|h <;> rw [if_pos h] <;> omega
  exact ⟨Or.inr ⟨P,mem,positive,Or.inl ⟨rfl,rfl⟩⟩,
    Or.inr ⟨P,mem,positive,Or.inr ⟨rfl,rfl⟩⟩⟩

theorem cap_path (C : Complete d) (A : ∀ b, Layout d b) (x y : Genuine d)
    (h : EqvGen (realStep trueEnd) x y) (c : Color d) (hc : color x=c) :
    ReflTransGen (ColorStep (pairs C A) c) (!x.1) (!y.1) := by
  have aux (u v : Genuine d) (rel : EqvGen (realStep trueEnd) u v) :
      color u=color v ∧ (ReflTransGen (ColorStep (pairs C A) (color u)) (!u.1) (!v.1) ∧
      ReflTransGen (ColorStep (pairs C A) (color u)) (!v.1) (!u.1)) := by
    induction rel with
    | rel a b edge =>
      obtain ⟨B,e,rfl,rfl⟩:=edge
      exact ⟨across B e,.single (single C A B e).1,.single (single C A B e).2⟩
    | refl x => exact ⟨rfl,.refl,.refl⟩
    | symm u v _ ih =>
      rw [←ih.1]
      exact ⟨rfl,ih.2.2,ih.2.1⟩
    | trans u v w _ _ a b =>
      have bf:=b.2.1; have br:=b.2.2
      rw [←a.1] at bf br
      exact ⟨a.1.trans b.1,a.2.1.trans bf,br.trans a.2.2⟩
  exact hc ▸ (aux x y h).2.1

#print axioms cap_path
end RegularJordan.ActualSlots.Cap.GapLedger

-- Contents: audit.PhysicalGapDiagram
/-! On the original physical system, two dihedral readings directly
supply the disk checker and the matched unordered colors. The boundary
input is the true gap relation from the chi-one theorem, and its only
other argument is which *original component* is a disk. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap.GapLedger
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function Relation
open CurvedJ3 CurvedJ3.AuditGap CurvedJ3.AuditPort CurvedJ3.AuditNamedCaps
open CurvedJ3.AuditRim CurvedJ3.GapMachine CurvedJ3.GapLeafDisk CurvedJ3.GapLongIndex
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

private def asCircle {a : List Nat} {f : Vertex0 d b→Nat}
    (r : RealReading d b a f) [NeZero a.length] : PhysicalCircle a.length (edgeKey (d:=d) (b:=b)) :=
  ⟨r.sites,r.ports,r.flags⟩

private theorem quotient_code (ns : List (Color d)) (C : Complete d) (m : Bool→Finset Plane)
    (x : Vertex0 d b) : realCode ns C m b x/2=ns.idxOf (vertexColor (C b) x) := by
  change (2*ns.idxOf (vertexColor (C b) x)+(decide (x.1∈m b)).toNat)/2=_
  cases h : decide (x.1∈m b) <;> simp [Bool.toNat]
  omega

theorem diagram (C : Complete d) (m : Bool→Finset Plane) (ns : List (Color d))
    (f : Color d→Shape) (all : ∀ x,x∈ns)
    {sh : List Shape} (sorted : ns.map f=sh) {ys : List Occupancy}
    (alloc : List.Forall₂ (fun x y=>∃ k≤x.w,split x k=y) sh ys)
    {a b : List Nat} (S : RealReading d false a (realCode ns C m false))
    (T : RealReading d true b (realCode ns C m true))
    (sa : Accounts a (quotas sh ys true)) (tb : Accounts b (quotas sh ys false))
    (bd : ∀ x y : Genuine d,color x=color y → (f (color x)).negative=false →
      EqvGen (Disk.realStep trueEnd) x y) (k : Nat) :
    let nu:=number CapPort.tag S.ports T.ports
    let P:=numberedPairs nu (bandList d)
    DiskWalks (layout k sh ys a b) P ∧ ∀ p∈P,SameColors (entry a b p.1) (entry a b p.2) := by
  intro nu P
  letI : NeZero a.length:=⟨S.positive.ne'⟩
  letI : NeZero b.length:=⟨T.positive.ne'⟩
  let F := fun x : Genuine d=>ns.idxOf (color x)
  let si := (toSites C).trans (Disk.siteNumber S.sites T.sites)
  let L := layout k sh ys a b
  have flags (z : CapPort.End d) : Sym2.mk (si (trueEnd z false)).val (si (trueEnd z true)).val =
      Sym2.mk (nu z).val (nx L (nu z).val) := by
    have E:=congrArg (Sym2.map Fin.val) (Disk.physical_flags CapPort.tag (asCircle S) (asCircle T)
      wingSite wingSite wing_ends wing_ends z)
    simpa only [si,Equiv.trans_apply,same_numbered_ends,asCircle,Sym2.map_mk,
      nu,Disk.numbered_next (k:=k) (sh:=sh) (ys:=ys) a b,L] using E
  let h := fun v : Vertex0 d false⊕Vertex0 d true => ns.idxOf (v.elim (vertexColor (C false)) (vertexColor (C true)))
  have atSite (x : Genuine d) : col L (si x).val=F x := by
    have E:=Disk.colored_letters (m:=k) (sh:=sh) (ys:=ys) a b S.sites T.sites h
      (fun i=>by rw [S.digits]; exact quotient_code ns C m _)
      (fun i=>by rw [T.digits]; exact quotient_code ns C m _) (toSites C x)
    exact E.trans (congrArg ns.idxOf (color_at_site C x))
  have mates (B : Band d) (e : Bool) : F (trueEnd (B,false) e)=F (trueEnd (B,true) e) :=
    congrArg ns.idxOf (across B e)
  constructor
  · apply Disk.walks_of_actual L rfl si nu trueEnd (bandList d) band_in_list flags F atSite mates
    · intro x y he hn
      apply bd x y (equal_actual_labels ns (all _) (all _) he)
      have eq:=neg_at (m:=k) (ys:=ys) (a:=a) (b:=b) ns f (color x) (all _)
      rw [sorted] at eq
      exact eq.symm.trans hn
    · exact Disk.actual_totals k a b alloc sa tb
  · exact Disk.matching_colors a b si nu trueEnd (bandList d) flags F atSite mates

#print axioms diagram
end RegularJordan.ActualSlots.Cap.GapLedger

-- Contents: audit.PhysicalOriginalPort
/-! Use the same actual boundary-gaps proof, projected to the two cap
tags, also for the six square--hexagon and all triangle port guards. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap.GapLedger
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function Relation
open CurvedJ3 CurvedJ3.AuditPort CurvedJ3.AuditNamedCaps CurvedJ3.AuditRim CurvedJ3.PairedCaps
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

theorem named_guard {m : Bool→Finset Plane} (keep : Retains d m) (sides : ∀ b,Sides d m b)
    (C : Complete d) (A : ∀ b,Layout d b) (f : Color d→Shape) (ns : List (Color d))
    (perm : ns.Perm (namedComponents d))
    (bd : ∀ x y : Genuine d,color x=color y → (f (color x)).negative=false →
      EqvGen (Disk.realStep trueEnd) x y) :
    portTest (ns.map (siteOcc (tagged C A m false) (tagged C A m true) f))
      (crossNumber (pairs C A))=true := by
  rw [←tagged_occupancy C A m f]
  apply physical_portTest_named keep sides A (fun t=>(f t).negative) ns perm
  intro c sourceSeen targetSeen nonnegative
  have out : component c.out=c := Quotient.out_eq c
  obtain ⟨s⟩:Nonempty (Gaps c.out false) :=
    (shade_present C A c.out false).mp (by rw [out]; exact sourceSeen)
  obtain ⟨t⟩:Nonempty (Gaps c.out true) :=
    (shade_present C A c.out true).mp (by rw [out]; exact targetSeen)
  have atCap {b : Bool} (g : Gaps c.out b) : color (Sigma.mk b g.1)=c :=
    ((inComponent_color c.out g.1).mp g.2).symm.trans out
  have e:=bd ⟨false,s.1⟩ ⟨true,t.1⟩ ((atCap s).trans (atCap t).symm) (by rw [atCap s]; exact nonnegative)
  exact cap_path C A ⟨false,s.1⟩ ⟨true,t.1⟩ e c (atCap s)

theorem numbered_guard {m : Bool→Finset Plane} (keep : Retains d m) (sides : ∀ b,Sides d m b)
    (C : Complete d) (A : ∀ b,Layout d b) (f : Color d→Shape) (ns : List (Color d))
    (perm : ns.Perm (namedComponents d)) {l r : Nat} (s : Fin l≃Port d false) (t : Fin r≃Port d true)
    (bd : ∀ x y : Genuine d,color x=color y → (f (color x)).negative=false →
      EqvGen (Disk.realStep trueEnd) x y) :
    portTest (ns.map (siteOcc (tagged C A m false) (tagged C A m true) f))
      ((numberedPairs (number CapPort.tag s t) (bandList d)).countP (GapCensusGuard.cross l))=true := by
  have E:=count_cross CapPort.tag s t (bandList d)
  change _=((bandList d).countP (fun B=>CapPort.tag (B,false)!=CapPort.tag (B,true))) at E
  rw [show (numberedPairs (number CapPort.tag s t) (bandList d)).countP (GapCensusGuard.cross l)=_ from E,
    ←crossNumber_bandList C A]
  exact named_guard keep sides C A f ns perm bd

#print axioms named_guard
#print axioms numbered_guard
end RegularJordan.ActualSlots.Cap.GapLedger
