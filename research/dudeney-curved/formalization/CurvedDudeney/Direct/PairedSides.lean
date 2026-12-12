import CurvedDudeney.Direct.SquarePair

/-! In the exceptional case the actual return pairing exchanges two
whole opposite sides. The flags at the two ends lead to different disks. -/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier.Assignment
open Set Beta DiskCount
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {J : IncidenceGeometry I} {S : SkeletonCertificate F}
  {A : Type} (L : Assignment A) {G : Finset (Band (Occ F))}

/-- The named bands are members of the original pairing, in its own
coordinates. In particular the leg for later corner transport is P.legs g. -/
def PairedSides (P : (system J S).straight.Pairing G) :=
  ∃ (g : ↥G) (a b : Occ F) (i j : Fin 4),
    g.val = (layout F).lines.whole a ∧ (P.mate g).val = (layout F).lines.whole b ∧
    WholeSide G i a ∧ WholeSide G j b ∧ Across i j ∧
    L.locate (siteAt a 0) ≠ L.locate (siteAt a (len a.2))

variable [Fintype A]

theorem paired_sides (H : L.Geometry J S) (ends : L.KeepsEnds F)
    (P : (system J S).straight.Pairing G)
    (cover : Band.Cover ((system J S).straight.points (system J S).matching.regular) G)
    {m jT jS LT LS : ℕ}
    (counts : Counts (L.components J S H).rows m jT jS LT LS)
    (two : total (L.components J S H).rows sd = 2)
    (eq : G = initial F) (sides : OppositeBands G) (blocked : BlockedPair J)
    (touch : ∀ b ∈ (layout F).outer, b.1 = false →
      ∃ t, (t = 0 ∨ t = len b.2) ∧ OuterCorner .source (chart b t))
    (full : ∀ b ∈ (layout F).outer, b.1 = true → len b.2 = equalAreaSide →
      ∃ i, WholeSide (initial F) i b ∧ ¬ Blocked J i) : L.PairedSides P := by
  subst G
  obtain ⟨a, _, _, pair⟩ := sides
  obtain ⟨i, ha⟩ : ∃ i, WholeSide (initial F) i a :=
    pair.elim (fun h => ⟨_, h.1⟩) (fun h => ⟨_, h.1⟩)
  have out := (initial_outer a).mp ha.2.1
  let g : ↥(initial F) := ⟨_, ha.2.1⟩
  obtain ⟨b, hb, e⟩ := Finset.mem_map.mp (P.mate g).property
  have mate : (P.mate g).val = (layout F).lines.whole b := e.symm
  have leg := P.legs g
  have width := P.equal g
  rw [mate] at leg width
  have recvs : L.Receives a b := L.receives H ends leg (cover.gaps _ g.property) width
  have bit := L.mate_square (H := H) counts two ha recvs (touch b hb)
  have lenB : len b.2 = equalAreaSide := by
    change (len a.2 - 0) / 2 = (len b.2 - 0) / 2 at width
    linarith [ha.length]
  obtain ⟨j, whole, free⟩ := full b hb bit lenB
  obtain ⟨k, first, clear⟩ := full a out ha.1 ha.length
  have diff : k ≠ j := by
    rintro rfl
    have ab := outer_unique J S out (first.1.trans whole.1.symm)
      (first.2.2.trans whole.2.2.symm)
    apply P.free g
    apply Subtype.ext
    exact mate.trans (congrArg (layout F).lines.whole ab.symm)
  have opp := opposite_of_free blocked clear free diff
  exact ⟨g, a, b, k, j, rfl, mate, first, whole, opp,
    L.separated (H := H) counts two first whole opp recvs⟩

end CurvedDudeney.Direct.Carrier.Assignment
