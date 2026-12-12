import CurvedDudeney.Direct.Subdivision

/-!
Return intervals are paired without assuming a finite graph of interior
trajectories. A first leg fits inside a target gap. The reverse leg fits
inside the starting gap, forcing both inclusions to be exact.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Straight
open Set ExteriorGap
variable {X A : Type} {M : Matching X} (S : Straight M A)
  {g h k : Band A} {F : Finset (Band A)}

/-- The coordinate t is measured from the source midpoint. -/
structure Leg (g h : Band A) where
  time : ℕ
  motion : Motion
  lower : h.lo ≤ motion.center - g.rad
  upper : motion.center + g.rad ≤ h.hi
  path : ∀ t : Window g.rad, ∃ x y,
    S.carrier x = g.label ∧ S.pos x = g.mid + t ∧ M.regular x ∧
    First M.step M.terminal x time ∧ run M.step time x = y ∧
    S.carrier y = h.label ∧ S.pos y = motion.eval t ∧ M.regular y

theorem leg [Finite A] (H : Band.Cover (S.points M.regular) F) (hg : g ∈ F) :
    ∃ h ∈ F, Nonempty (S.Leg g h) := by
  have gap := H.gaps g hg
  have initial (t : Window g.rad) : S.points M.regular g.label (g.mid + t) := by
    have ht := t.property
    rw [mem_Ioo] at ht
    exact gap.filled _ (by linarith [g.lo_eq]) (by linarith [g.hi_eq])
  choose f hf using initial
  have shape : S.Wide f := ⟨g.label, ⟨g.mid, false⟩, fun j => ⟨(hf j).1, (hf j).2.1⟩⟩
  obtain ⟨n, ⟨a, u, runShape⟩, returned⟩ :=
    S.uniform gap.radius shape (fun j => (hf j).2.2)
  have reg (t : Window g.rad) : M.regular (imageAt M.step f n t) :=
    (M.paired (hf t).2.2.1 (returned t).2 ⟨n, (returned t).1, rfl⟩).1
  have fill (z : ℝ) (l : u.center - g.rad < z) (r : z < u.center + g.rad) :
      S.points M.regular a z := by
    obtain ⟨j, hj⟩ := u.onto (show z ∈ Ioo _ _ from ⟨l, r⟩)
    exact ⟨_, (runShape j).1, (runShape j).2.trans hj, reg j⟩
  have l : u.center - g.rad < u.center := sub_lt_self _ gap.radius
  have r : u.center < u.center + g.rad := lt_add_of_pos_right _ gap.radius
  obtain ⟨h, hh, hit⟩ := H.covers a u.center (fill _ l r)
  obtain ⟨lo, hi⟩ := (H.gaps h hh).bounds hit l r fill
  refine ⟨h, hh, ⟨⟨n, u, lo, hi, fun t => ?_⟩⟩⟩
  exact ⟨f t, _, (hf t).1, (hf t).2.1, (hf t).2.2, (returned t).1, rfl,
    (runShape t).1.trans hit.1.symm, (runShape t).2, reg t⟩

namespace Leg
variable {S}

theorem radius (L : S.Leg g h) : g.rad ≤ h.rad := by
  change g.rad ≤ (h.hi - h.lo) / 2
  linarith [L.lower, L.upper]

theorem center (L : S.Leg g h) (eq : g.rad = h.rad) : L.motion.center = h.mid := by
  linarith [L.lower, L.upper, h.lo_eq, h.hi_eq]

/-- The affine extension exists even when the alternating walk itself
cannot be evaluated at a cut. -/
def extend (L : S.Leg g h) (z : ℝ) := L.motion.eval (z - g.mid)

theorem maps (L : S.Leg g h) {x : X} (hx : g.Has (S.carrier x) (S.pos x)) :
    ∃ y, M.Returns x y ∧ h.Has (S.carrier y) (S.pos y) ∧ S.pos y = L.extend (S.pos x) := by
  obtain ⟨a, l, r⟩ := hx
  let t : Window g.rad := ⟨S.pos x - g.mid, by
    constructor <;> linarith [g.lo_eq, g.hi_eq]⟩
  obtain ⟨w, y, aw, zw, _, first, result, ay, zy, _⟩ := L.path t
  have same : w = x := S.unique w x (aw.trans a) (by rw [zw]; dsimp [t]; linarith)
  subst w
  have inside := L.motion.inside t
  rw [mem_Ioo] at inside
  refine ⟨y, ⟨L.time, first, result⟩, ⟨ay.symm, ?_, ?_⟩, zy⟩ <;>
    linarith [L.lower, L.upper]

/-- The inverse itinerary cannot lead to a different gap. -/
theorem back (L : S.Leg g h) (R : S.Leg h k)
    (hg : Band.Gap (S.points M.regular) g) (hk : Band.Gap (S.points M.regular) k) :
    k = g := by
  obtain ⟨x, y, a, z, hx, first, ret, b, w, hy⟩ := L.path (origin hg.radius)
  have zx : S.pos x = g.mid := by simpa [origin] using z
  have wy : S.pos y = L.motion.center := by simpa [origin] using w
  have hit : h.Has (S.carrier y) (S.pos y) :=
    ⟨b.symm, by linarith [L.lower, hg.radius], by linarith [L.upper, hg.radius]⟩
  obtain ⟨x', rev, hit', _⟩ := R.maps hit
  have same := M.unique rev (M.paired hx.1 hy.1 ⟨L.time, first, ret⟩).2.1
  subst x'
  rw [a, zx] at hit'
  exact hk.unique hg hit' hg.center

theorem free (L : S.Leg g g) (hg : Band.Gap (S.points M.regular) g) : False := by
  obtain ⟨x, y, a, z, _, first, ret, b, w, _⟩ := L.path (origin hg.radius)
  have zx : S.pos x = g.mid := by simpa [origin] using z
  have wy : S.pos y = L.motion.center := by simpa [origin] using w
  exact M.noLoop first (ret.trans (S.unique y x (b.trans a.symm)
    (wy.trans ((L.center rfl).trans zx.symm))))

theorem continuous (L : S.Leg g h) : Continuous L.extend :=
  L.motion.continuous.comp (continuous_id.sub continuous_const)

theorem endpoints (L : S.Leg g h) (eq : g.rad = h.rad) :
    (L.extend g.lo = h.lo ∧ L.extend g.hi = h.hi) ∨
    (L.extend g.lo = h.hi ∧ L.extend g.hi = h.lo) := by
  unfold extend
  rw [show g.lo - g.mid = -g.rad by linarith [g.lo_eq],
    show g.hi - g.mid = g.rad by linarith [g.hi_eq]]
  have ends := L.motion.endpoints g.rad
  rw [L.center eq, eq, h.lo_eq, h.hi_eq] at ends
  rw [eq]
  exact ends

end Leg

/-- All data are indexed just by the refined exterior intervals. -/
structure Pairing (F : Finset (Band A)) where
  mate : ↥F → ↥F
  legs : ∀ b, S.Leg b.val (mate b).val
  inverse : Function.Involutive mate
  free : ∀ b, mate b ≠ b
  equal : ∀ b, b.val.rad = (mate b).val.rad

theorem pairing [Finite A] (H : Band.Cover (S.points M.regular) F) :
    Nonempty (S.Pairing F) := by
  have existsMate (b : ↥F) : ∃ c : ↥F, Nonempty (S.Leg b.val c.val) := by
    obtain ⟨c, hc, L⟩ := S.leg H b.property
    exact ⟨⟨c, hc⟩, L⟩
  choose p hp using existsMate
  let L (b : ↥F) := Classical.choice (hp b)
  have inv : Function.Involutive p := fun b => Subtype.ext
    ((L b).back (L (p b)) (H.gaps _ b.property) (H.gaps _ (p (p b)).property))
  refine ⟨⟨p, L, inv, ?_, ?_⟩⟩
  · intro b same
    have loop := L b
    rw [same] at loop
    exact loop.free (H.gaps _ b.property)
  · intro b
    exact le_antisymm (L b).radius (by simpa only [inv b] using (L (p b)).radius)

end CurvedDudeney.Direct.Straight
