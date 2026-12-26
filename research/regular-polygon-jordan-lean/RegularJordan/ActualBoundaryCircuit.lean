import RegularJordan.RimFlagPair
import RegularJordan.MaterialBandTrail
import RegularJordan.MaterialCircuit

/-! The closed true-endpoint walks of a specified surviving component.
The switch at a refined cap vertex is a horizontal contact at the
actual vertex. Reversal is of one physical band read with its own
true history, not a formal interchange of the two owner motions. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap.Circuit
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function Equiv MaterialRoute
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}

def node (u : Flag d) : ActualSlots.State d :=
  if u.1.2 then lastState u.1.1 u.2 else firstState u.1.1 u.2

theorem shared_time (B : Band d) (e : Bool) : MaterialWing.wholeTime B e=Cap.trueTime B e := by
  have h := (limits_spec B).2
  cases e
  · change sInf B.1.1=low B
    rw [h,csInf_Ioo (limits_spec B).1]
  · change sSup B.1.1=high B
    rw [h,csSup_Ioo (limits_spec B).1]

theorem node_at (u : Flag d) : site (node u)=location u := by
  obtain ⟨⟨B,b⟩,e⟩ := u
  cases b
  · exact (first_site B e).trans (congrArg (fun s => (CapPort.tag (B,false),CapPort.point (B,false) s)) (shared_time B e))
  · exact (last_site B e).trans (congrArg (fun s => (CapPort.tag (B,true),CapPort.point (B,true) s)) (shared_time B e))

def travel (u : Flag d) : Trail d (node u) (node (bandFlip d u)) := by
  obtain ⟨⟨B,b⟩,e⟩ := u
  cases b
  · exact actualTrail B e
  · exact (actualTrail B e).reverse

abbrev Among (p : Pieces d) := { f : Flag d // linked p (node f).slot }
abbrev Side (p : Pieces d) := { s : BandSide d // linked p (firstState s.1 s.2).slot }
def bandTurn (p : Pieces d) (f : Among p) : Among p := ⟨bandFlip d f.val,walk_stays f.2 (travel f.val).legal⟩
theorem bandTurnInv (p : Pieces d) : Involutive (bandTurn p) :=
  fun f => Subtype.ext (involBand f.val)
def B (p : Pieces d) : Perm (Among p) := (bandTurnInv p).toPerm _
theorem Bfree (p : Pieces d) (f : Among p) : B p f≠f :=
  fun e => band_free f.val (congrArg Subtype.val e)

def toSide (p : Pieces d) (f : Among p) : Side p := by
  obtain ⟨⟨⟨z,b⟩,e⟩,h⟩ := f
  cases b
  · exact ⟨(z,e),h⟩
  · exact ⟨(z,e),walk_stays h (actualTrail z e).reverse.legal⟩

theorem realFiber (p : Pieces d) : CurvedJ3.StarOrder.Fiber (toSide p) (B p) where
  onto := by
    rintro ⟨⟨z,e⟩,h⟩
    exact ⟨⟨((z,false),e),h⟩,rfl⟩
  stay := by
    rintro ⟨⟨⟨z,b⟩,e⟩,h⟩; cases b <;> rfl
  partners := by
    rintro ⟨⟨⟨z,b⟩,u⟩,h⟩ ⟨⟨⟨w,c⟩,v⟩,k⟩ eq
    cases b <;> cases c <;>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (congrArg Subtype.val eq) <;>
      first | exact Or.inl rfl | exact Or.inr rfl

variable (full : ∀ b,(⋃ z : Port d b,fullClosed z)=rim d b)
theorem meet_true (u : Flag d) : site (node u)=site (node (turn full u)) :=
  (node_at u).trans ((turn_at full u).1.symm.trans (node_at _).symm)
def gapTurn (p : Pieces d) (f : Among p) : Among p :=
  ⟨turn full f.val,extend (a:=node f.val) (c:=node (turn full f.val)) f.2 (meet_true full f.val)⟩
theorem gapTurnInv (p : Pieces d) : Involutive (gapTurn full p) :=
  fun f=>Subtype.ext (involGap full f.val)
def A (p : Pieces d) : Perm (Among p) := (gapTurnInv full p).toPerm _
theorem Afree (p : Pieces d) (f : Among p) : A full p f≠f :=
  fun h => (turn_at full f.val).2 (congrArg Subtype.val h)

def nextHop (p : Pieces d) (f : Among p) :
    Trail d (node f.val) (node (((A full p * B p) f).val)) :=
  (travel f.val).contact (meet_true full (bandFlip d f.val))

abbrev Loop (p : Pieces d) := BoundaryCensus.Component (A full p) (B p)
def closedTrail (p : Pieces d) (j : Loop full p) :
    Trail d (node j.out.val) (node j.out.val) :=
  MaterialCircuit.circle (A full p * B p) (fun f => node f.val) (nextHop full p) j.out

theorem travel_count (f : Flag d) (w : ActualSlots.State d→ℤ) (inv : ∀ x,w (flip x)=w x) :
    (travel f).tally w=∑ j : Fin f.1.1.route.time,w (atVisit (⟨f.1.1,j⟩ : Visit d) f.2) := by
  obtain ⟨⟨z,b⟩,e⟩ := f
  cases b
  · exact tally_visits z e w
  · exact ((actualTrail z e).reverse_tally w inv).trans (tally_visits z e w)

theorem complete_census (p : Pieces d) [inst : Fintype (Loop full p)] [Fintype (Side p)]
    (w : ActualSlots.State d→ℤ) (inv : ∀ x,w (flip x)=w x) :
    (∑ j : Loop full p,(closedTrail full p j).tally w)=
      ∑ s : Side p,∑ j : Fin s.1.1.route.time,w (atVisit (⟨s.1.1,j⟩ : Visit d) s.1.2) := by
  classical
  let h := MaterialCircuit.all_weights (A full p) (B p) (toSide p) (realFiber p)
    (gapTurnInv full p) (bandTurnInv p) (Afree full p) (Bfree p) (fun f=>node f.val)
    (nextHop full p) w (fun s : Side p=>∑ j : Fin s.1.1.route.time,
      w (atVisit (⟨s.1.1,j⟩ : Visit d) s.1.2))
  rw [Subsingleton.elim inst (MaterialCircuit.compFT (A full p) (B p))]
  apply h
  rintro ⟨⟨⟨z,b⟩,e⟩,_⟩
  cases b
  · exact travel_count ((z,false),e) w inv
  · exact travel_count ((z,true),e) w inv

#print axioms node_at
#print axioms complete_census
end RegularJordan.ActualSlots.Cap.Circuit
