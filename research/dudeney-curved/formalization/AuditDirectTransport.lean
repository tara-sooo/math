import CurvedDudeney.Direct.PairedSides
import CurvedDudeney.Direct.ReturnTrace
import CurvedDudeney.Direct.CylinderSpace
import Lean.Util.CollectAxioms

/-! Check limiting endpoint transport and the separation of return strips. -/

open Lean Elab Command CurvedDudeney.Direct CurvedDudeney.Direct.Carrier in
run_cmd do
  let roots := #[``kept_other, ``kept_switch, ``Assignment.same_fiber,
    ``Assignment.track_limit, ``Assignment.gap_kept, ``Assignment.leg_limit,
    ``Assignment.leg_end, ``Assignment.leg_trace,
    ``Sides.outer_gap, ``outer_unique, ``triangle_tip, ``square_full, ``WholeSide.tips,
    ``blocked_pair, ``opposite_of_free, ``Across.disjoint, ``Assignment.receives,
    ``Assignment.mate_square, ``Assignment.separated, ``Assignment.paired_sides,
    ``closed_unique, ``Matching.prefix_unique, ``Matching.reverse_crossing,
    ``Straight.Leg.wide, ``Straight.Pairing.visit_unique,
    ``base_eq, ``return_avoids_kept, ``return_not_mark, ``return_unmarked,
    ``strips_disjoint, ``strip_segment, ``removed_compact, ``removed_unmarked,
    ``kept_avoids_strips,
    ``residual_pieces, ``strip_arcs, ``StripArcs.pieces_exist, ``StripArcs.stays,
    ``StripArcs.marked_site, ``StripArcs.vertical, ``StripArcs.keeps_ends,
    ``StripArcs.retained, ``StripArcs.classification,
    ``StripArcs.cylinder_continuous, ``StripArcs.cylinder_interior, ``StripArcs.patch_connected,
    ``StripArcs.space_compact, ``StripArcs.adjacent_iff]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in roots do
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do throwError "Unexpected dependency of {name} on {dep}"
    logInfo m!"{name} depends on {deps}"
