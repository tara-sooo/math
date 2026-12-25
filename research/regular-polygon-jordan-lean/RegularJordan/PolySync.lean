import CurvedDudeney.Gamma.ExchangeR2
import CurvedDudeney.Delta.RoundTwoArcs
import Schoenflies.MatchedArc

/-!
# Removing the transport ambiguity of a matched class of Jordan arcs

No endpoint ordering, arclength, or tame tangent is an input. An arc
stabilizer can only preserve or exchange its endpoints; if it preserves
the start it fixes the entire arc. On a nonlinear planar arc this makes
the *ambient Euclidean motion* unique. The entire stabilizer, not merely
one chosen swap, fixes a common strictly interior split point.

The compact-prefix rigidity of the project's Dudeney development is
reused without any of its special triangle or square hypotheses.
-/

noncomputable section
open Set CurvedDudeney CurvedDudeney.Gamma

namespace CurvedJ3.PolyReplace

/-- Parameter change actually induced by a congruence of two arc images. -/
def arcParamMove (a b : Arc) (g : Plane ≃ᵢ Plane) (h : g '' a.carrier = b.carrier) :
    ArcParam ≃ₜ ArcParam :=
  ((arcChart a).trans ((g.toHomeomorph.image a.carrier).trans (Homeomorph.setCongr h))).trans
    (arcChart b).symm

theorem arcParamMove_actual (a b : Arc) (g : Plane ≃ᵢ Plane)
    (h : g '' a.carrier = b.carrier) (t : ArcParam) :
    b.point (arcParamMove a b g h t) = g (a.point t) := by
  exact congrArg Subtype.val ((arcChart b).apply_symm_apply
    (((g.toHomeomorph.image a.carrier).trans (Homeomorph.setCongr h)) ((arcChart a) t)))

/-- A motion carrying an arc onto an arc must preserve or exchange its
two endpoints, with the behavior on the whole parameter interval. -/
theorem arcParamMove_orders (a b : Arc) (g : Plane ≃ᵢ Plane)
    (h : g '' a.carrier = b.carrier) :
    (StrictMono (arcParamMove a b g h) ∧ g a.start=b.start ∧ g a.finish=b.finish) ∨
    (StrictAnti (arcParamMove a b g h) ∧ g a.start=b.finish ∧ g a.finish=b.start) := by
  let u := arcParamMove a b g h
  have ht (t : ArcParam) : b.point (u t) = g (a.point t) := arcParamMove_actual a b g h t
  rcases u.continuous.strictMono_of_inj_boundedOrder' u.injective with hinc | hdec
  · have hbot : u ⊥ = ⊥ := eq_bot_iff.mpr (by
      obtain ⟨t,ht'⟩ := u.surjective ⊥
      exact (hinc.monotone (bot_le : ⊥ ≤ t)).trans_eq ht')
    have htop : u ⊤ = ⊤ := eq_top_iff.mpr (by
      obtain ⟨t,ht'⟩ := u.surjective ⊤
      exact ht'.symm.le.trans (hinc.monotone (le_top : t ≤ ⊤)))
    exact Or.inl ⟨hinc,(ht ⊥).symm.trans (congrArg b.point hbot),
      (ht ⊤).symm.trans (congrArg b.point htop)⟩
  · have hbot : u ⊥ = ⊤ := eq_top_iff.mpr (by
      obtain ⟨t,ht'⟩ := u.surjective ⊤
      rw [← ht']; exact hdec.antitone bot_le)
    have htop : u ⊤ = ⊥ := eq_bot_iff.mpr (by
      obtain ⟨t,ht'⟩ := u.surjective ⊥
      rw [← ht']; exact hdec.antitone le_top)
    exact Or.inr ⟨hdec,(ht ⊥).symm.trans (congrArg b.point hbot),
      (ht ⊤).symm.trans (congrArg b.point htop)⟩

/-- Fixing just the start of an actual setwise arc stabilization suffices
for pointwise identity on the actual arc. -/
theorem endpoint_fixes_arc (a : Arc) (g : Plane ≃ᵢ Plane)
    (h : g '' a.carrier = a.carrier) (h0 : g a.start = a.start) :
    ∀ x ∈ a.carrier, g x = x := by
  rcases arcParamMove_orders a a g h with ⟨hinc,_,_⟩ | ⟨_,hs,_⟩
  · let u := arcParamMove a a g h
    let v : ArcParam ≃o ArcParam := { toEquiv := u.toEquiv, map_rel_iff' := hinc.le_iff_le }
    exact increasing_arc_isometry_fixed a g v (fun t => (arcParamMove_actual a a g h t).symm)
  · exact (Alpha.arc_start_ne_finish a (h0.symm.trans hs)).elim

/-- Two congruences out of an arc which transport its start to the same
point agree pointwise on that entire arc, with no ambient rigidity
assumption on the arc's span. -/
theorem same_port_transports_eqOn (a : Arc) (f g : Plane ≃ᵢ Plane)
    (h : f '' a.carrier = g '' a.carrier) (h0 : f a.start = g a.start) :
    a.carrier.EqOn f g := by
  let k := f.trans g.symm
  have hc : k '' a.carrier = a.carrier := by
    change (fun x => g.symm (f x)) '' a.carrier = a.carrier
    rw [← image_image,h]
    exact g.toEquiv.symm_image_image a.carrier
  have hk := endpoint_fixes_arc a k hc (by change g.symm (f a.start)=a.start; rw [h0]; simp)
  intro x hx
  have hr := hk x hx
  change g.symm (f x) = x at hr
  simpa only [IsometryEquiv.apply_symm_apply] using congrArg g hr

/-- An embedded arc on a line equals the literal closed segment between
its old endpoints. Merely showing that segment inclusion holds would
not suffice for freezing the old drawing. -/
theorem linear_carrier_is_segment (a : Arc) (h : Collinear ℝ a.carrier) : a.IsStraight := by
  have hs : a.start ∈ a.carrier := ⟨_,rfl⟩
  have he : a.finish ∈ a.carrier := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ := (collinear_iff_of_mem hs).mp h
  have hn : d ≠ 0 := by
    rintro rfl
    obtain ⟨r,hr⟩ := hd a.finish he
    exact Alpha.arc_start_ne_finish a (by simpa using hr.symm)
  have hline : a.carrier ⊆ lineThrough a.start d := by
    intro x hx
    obtain ⟨r,rfl⟩ := hd x hx
    change (((r • d + a.start) 0) - a.start 0)*d 1 -
      (((r • d + a.start) 1) - a.start 1)*d 0 = 0
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
  have hseg := arc_contains_segment_of_line a _ _ hn hline
  have harc := Alpha.arc_upstream a
  exact harc.eq_of_subset_arc (Schoenflies.isArcBetween_segment (Alpha.arc_start_ne_finish a))
    harc (Subset.rfl) hseg

/-- The plane span statement follows from actual nonstraightness; it is
not an assumption of the arc transport interface. -/
theorem nonlinear_span (a : Arc) (hn : ¬ a.IsStraight) : affineSpan ℝ a.carrier = ⊤ := by
  apply (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Plane Plane).mpr
  by_contra hv
  have hd := Submodule.finrank_lt hv
  have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  have hcol : Collinear ℝ a.carrier := collinear_iff_finrank_le_one.mpr (by omega)
  exact hn (linear_carrier_is_segment a hcol)

/-- On an actually nonlinear arc, the moved set and the moved start
uniquely determine the *entire plane isometry*, also with reflections.
Thus transport of a new path is well defined once a port is marked. -/
theorem same_port_unique_motion (a : Arc) (hn : ¬ a.IsStraight) (f g : Plane ≃ᵢ Plane)
    (h : f '' a.carrier = g '' a.carrier) (h0 : f a.start = g a.start) : f=g := by
  let F := f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  let G := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  have ha : a.carrier.EqOn F G := same_port_transports_eqOn a f g h h0
  have he : F=G := AffineMap.ext_on (nonlinear_span a hn) ha
  apply IsometryEquiv.ext
  intro x
  exact congrArg (fun z : Plane →ᵃ[ℝ] Plane => z x) he

/-- There is a *strictly interior* split point fixed by the whole arc
stabilizer, independently of which occurrence path is used. This
includes arcs with nontrivial endpoint-swapping holonomy. -/
theorem common_stabilizer_split (a : Arc) :
    ∃ t : ArcParam, ⊥ < t ∧ t < ⊤ ∧
      ∀ g : Plane ≃ᵢ Plane, g '' a.carrier = a.carrier → g (a.point t)=a.point t := by
  classical
  by_cases hswap : ∃ f : Plane ≃ᵢ Plane, f '' a.carrier=a.carrier ∧ f a.start=a.finish
  · obtain ⟨f,hf,h0⟩ := hswap
    let u := arcParamMove a a f hf
    obtain hinc | ⟨hanti,_,h1⟩ := arcParamMove_orders a a f hf
    · exact (Alpha.arc_start_ne_finish a (hinc.2.1.symm.trans h0)).elim
    · have hu0 : u Delta.paramZero = Delta.paramOne :=
        a.injective ((arcParamMove_actual a a f hf Delta.paramZero).trans h0)
      have hu1 : u Delta.paramOne = Delta.paramZero :=
        a.injective ((arcParamMove_actual a a f hf Delta.paramOne).trans h1)
      obtain ⟨t,ht,_⟩ := Delta.endpoint_exchange_fixed u u.continuous hanti hu0 hu1
      have hne : Delta.paramZero ≠ Delta.paramOne := by
        intro heq; have := congrArg Subtype.val heq
        norm_num [Delta.paramZero,Delta.paramOne] at this
      have hlo : (⊥ : ArcParam) < t := lt_of_le_of_ne bot_le (by
        intro he; change Delta.paramZero = t at he; exact hne ((he.trans ht.symm).trans
          ((congrArg u he.symm).trans hu0)))
      have hhi : t < (⊤ : ArcParam) := lt_of_le_of_ne le_top (by
        intro he; change t = Delta.paramOne at he; exact hne ((hu1.symm.trans
          (congrArg u he.symm)).trans (ht.trans he)))
      refine ⟨t,hlo,hhi,?_⟩
      intro g hg
      rcases arcParamMove_orders a a g hg with ⟨_,hg0,_⟩ | ⟨_,hg0,_⟩
      · exact endpoint_fixes_arc a g hg hg0 _ ⟨t,rfl⟩
      · have hagree := same_port_transports_eqOn a g f (hg.trans hf.symm) (hg0.trans h0.symm)
        exact (hagree (mem_range_self t)).trans ((arcParamMove_actual a a f hf t).symm.trans
          (congrArg a.point ht))
  · let t : ArcParam := ⟨1/2,by constructor <;> norm_num⟩
    refine ⟨t,by change (0:ℝ)<1/2; norm_num,by change (1:ℝ)/2<1; norm_num,?_⟩
    intro g hg
    rcases arcParamMove_orders a a g hg with ⟨_,hg0,_⟩ | ⟨_,hg0,_⟩
    · exact endpoint_fixes_arc a g hg hg0 _ ⟨t,rfl⟩
    · exact (hswap ⟨g,hg,hg0⟩).elim

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.same_port_unique_motion
#print axioms CurvedJ3.PolyReplace.common_stabilizer_split
