import RegularJordan.ActualCapRim
import RegularJordan.ActualCapVisitAccess
import audit.OwnerCapCircle
import audit.NamedReading
import CurvedJ3.PortFromRims

/-! Actual zero-cross bridge and port-test input, without postulating the
connectedness of an assembled surface or inventing a virtual mixed color. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function Relation
open CurvedJ3.PairedCaps
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

theorem bridge_from_dissection {m : Bool→Finset Plane} (hm : Retains d m) (hs : ∀ b, Sides d m b)
    (A : ∀ b, Layout d b) :
    let C := complete_of_sides hm hs
    crossNumber (pairs C A)=0 → ∃ c∈shades C A false,c∈shades C A true := by
  intro C zero
  obtain ⟨p,v,w,hv,hw,mv,mw,ne⟩ :=
    CurvedJ3.AuditOwnerCircle.actual_zero_cross_slot hm hs (uncrossed C A zero)
  obtain ⟨se,te⟩ := mixed_at_slot p v w hv hw mv mw ne
  exact actual_mixed_color C A p se te

def namedComponents (d : System D) : List (Color d) := Finset.univ.toList

theorem rim_twice (C : Complete d) (A : ∀ b, Layout d b) (b : Bool) : 2≤(shades C A b).length := by
  let v := (covered_has_ports (C b)).some
  let Q := (A b).vertices.toFinset
  have two : 1<Q.card := Finset.one_lt_card.mpr ⟨src v,List.mem_toFinset.mpr ((A b).all_vertices _),
    dst v,List.mem_toFinset.mpr ((A b).all_vertices _),ends_ne v⟩
  have h := List.toFinset_card_of_nodup (A b).once_vertices
  change _<(A b).vertices.toFinset.card at two
  have bound : 2 ≤ (A b).vertices.length := two.trans_eq h
  simpa only [shades, List.length_map] using bound

theorem physical_portTest_named {m : Bool→Finset Plane} (hm : Retains d m) (hs : ∀ b, Sides d m b)
    (A : ∀ b, Layout d b) (bad : Color d→Bool) (names : List (Color d))
    (perm : names.Perm (namedComponents d)) :
    let C := complete_of_sides hm hs
    (∀ c∈shades C A false, c∈shades C A true → bad c=false →
      ReflTransGen (ColorStep (pairs C A) c) true false) →
    CurvedJ3.AuditPort.portTest (names.map (occupy (shades C A false) (shades C A true) bad))
      (crossNumber (pairs C A))=true := by
  intro C disk
  apply portTest_of_matching _ _ _ bad (actual_matches C A)
  · exact perm.nodup_iff.mpr (Finset.nodup_toList _)
  · exact fun c _ => perm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ c))
  · exact fun c _ => perm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ c))
  · exact rim_twice C A false
  · exact rim_twice C A true
  · exact fun c _ hc hd hb => disk c hc hd hb
  · exact bridge_from_dissection hm hs A

theorem physical_portTest {m : Bool→Finset Plane} (hm : Retains d m) (hs : ∀ b, Sides d m b)
    (A : ∀ b, Layout d b) (bad : Color d→Bool) :
    let C := complete_of_sides hm hs
    (∀ c∈shades C A false, c∈shades C A true → bad c=false →
      ReflTransGen (ColorStep (pairs C A) c) true false) →
    CurvedJ3.AuditPort.portTest ((namedComponents d).map (occupy (shades C A false) (shades C A true) bad))
      (crossNumber (pairs C A))=true :=
  physical_portTest_named hm hs A bad (namedComponents d) (List.Perm.refl _)

private theorem count_tagged_fst {α : Type*} [DecidableEq α] (c : α) (a : List (α×Bool)) :
    gapCount c (a.map Prod.fst)=a.count (c,true)+a.count (c,false) := by
  induction a with
  | nil => rfl
  | cons q l ih =>
    rcases q with ⟨x,t⟩
    unfold gapCount at ih ⊢
    cases t <;> by_cases e : x=c <;> simp_all +arith

theorem tagged_gap_count (C : Complete d) (A : ∀ k, Layout d k) (m : Bool→Finset Plane)
    (b : Bool) (x : Color d) :
    gapCount x (shades C A b)=(tagged C A m b).count (x,true)+(tagged C A m b).count (x,false) := by
  have eq : (tagged C A m b).map Prod.fst=shades C A b := by
    rw [tagged,List.map_map]
    rfl
  rw [← eq,count_tagged_fst]

theorem tagged_occupancy (C : Complete d) (A : ∀ k, Layout d k) (m : Bool→Finset Plane)
    (f : Color d→CurvedJ3.AuditPort.Shape) :
    occupy (shades C A false) (shades C A true) (fun x => (f x).negative)=
      CurvedJ3.AuditNamedCaps.siteOcc (tagged C A m false) (tagged C A m true) f := by
  funext x
  unfold occupy CurvedJ3.AuditNamedCaps.siteOcc
  rw [tagged_gap_count C A m false x,tagged_gap_count C A m true x]

/-- The table can use the original labelled finite physical sets
directly, without separate Boolean-predicate identification premises. -/
theorem tagged_true_count (C : Complete d) (A : ∀ k, Layout d k) (m : Bool→Finset Plane)
    (p : Pieces d) (b : Bool) :
    (tagged C A m b).count (component p,true)=Nat.card (TrueTip m p b) := by
  rw [tagged_count]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => decide_eq_true_iff))

theorem tagged_flat_count (C : Complete d) (A : ∀ k, Layout d k) (m : Bool→Finset Plane)
    (p : Pieces d) (b : Bool) :
    (tagged C A m b).count (component p,false)=Nat.card {x : Vertices p b // x.1∉m b} := by
  rw [tagged_count]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => decide_eq_false_iff_not))

#print axioms tagged_true_count
#print axioms tagged_flat_count
#print axioms tagged_occupancy
#print axioms bridge_from_dissection
#print axioms physical_portTest_named
#print axioms physical_portTest
end RegularJordan.ActualSlots.Cap
