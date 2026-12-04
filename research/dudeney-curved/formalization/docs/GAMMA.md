# γ implementation checkpoint

Base: eeaed35f54fcd36611679311caf10c5d21db2c18; R2 §§5–7 at 86e9ef98c57c541a31e3ab1f96f4de5295a3340d.

Status: partial source implementation; kernel/CI status must be read from the
branch's dedicated workflow. Neither Circularity nor Terminal is discharged.
No change to the common definitions, dependency locks, or other roles.

## Source lemmas
- compact_image_eq_of_subset, nested_congruent_eq, nested_bisection_eq: compact metric self-inclusion and uniqueness of isometric bisection (given the ordered compact subarcs).
- compact_prefix, prefix_subset_iff, prefix_eq_of_isometry, increasing_arc_isometry_fixed: ordered compact arc prefixes and the increasing stabilizer.
- reduced_two_vertex_counts, reduced_one_vertex_count, branching_degree_list:
  numerical reduced graph classification, not yet graph suppression.
- rotation_coordinates_commute, exchange_commute_at_cut,
  commuting_preserves_unique_fixed, rotation_coordinates_unique_fixed: affine commutation and unique fixed point.
- exchange_circular_of_fixed: common center and actual dense simple exchange orbit.
- circular_forward/backward/step/reachable, circular_of_root_fixed:
  propagation along original graph transports.
- actual_word_transport: each word of original oriented edges follows the actual consecutive states of the same ray.
- corner_component_congruence, leaf_count, perpendicular_parameters:
  arithmetic of terminal graph and strict crossing parameters.
- triangle_component_tree_counts, triangle_cone_diameter_equality: terminal tree counts and cone diameter equality.
- interior_disjoint_of_regular_closed, actual_two_cut_interiors_disjoint: actual nested-cut disjointness with Alpha's JordanPieceTopology proof parameter.
- perpendicular_coordinate_meeting: the actual coordinate meeting equations.

RootReturn is a local interface proposal, not an assumed theorem. It fixes the
same RecurrentCore and SimpleRay, the root arc, strict return indices, original
owner and point, actual original oriented edge words with color, owners, attachments and consecutive ray transport at each link, and reachability via original whole-destination attachments.
This reachability is to be proved (or replaced with a path-composite transport
interface if necessary); no arbitrary geometric graph may substitute for it.

## Remaining proof obligations and shared-type proposals
1. Beta: finite ordered attachment partitions (nondegenerate, disjoint relative
   interiors, endpoints and coverage by color), nonlinear maximal arcs, actual
   alternating successor links including inverse directions, phase, sign of
   ordered maps, endpoint/gap/charge data and minimality. RecurrentCore currently
   records coverage and dense visits but not these properties. Strengthen with
   proof fields indexed by the same R and G; do not modify the audited Statement.
2. Gamma: prove degree excess and actual path suppression with composed maps
   and return words, full classification and periodic exclusions (dumbbell,
   same-color bouquet, unequal whole theta paths). Construct RootReturn or a
   replacement transport witness with actual branch words, domain/range
   ordered partitions, sign equals physical determinant, and true first returns.
3. Gamma: orientation-reversing compact arc stabilizers, deriving the actual ordered arc partitions and isometric bisections,
   unchanged-order periodicity, both-reversed monotonicity, one-reversal
   inducing with positive-diameter termination; eliminate translations using
   bounded simple dense returns and nonlinearity. Derive rotational coordinate
   form and nonzero fixed-point determinant from the actual orientation-preserving isometries.
4. Gamma/Beta: transport radius and two active charges; finite port path
   argument excluding the full triple with three circular germs. Preserve
   actual marked owner incidences and original physical positions.
5. Alpha: first-exit sector identities, limiting angles and isometry invariance
   including reflections; original split local links, corner owner uniqueness,
   straight-through and no transverse crossing. These are explicit proof inputs.
6. Gamma: finite angle correspondence graph on intrinsic occurrences, wedge
   sums, component congruence, tree/path classification and actual straight
   segment transport. Opposite square corners in one piece exclusion, outer
   junction placement, endpoint component tracking, two actual length-a
   perpendicular seams from distinct sides, containment and coordinate crossing.
7. Discharge Circularity and Terminal for the strengthened real recurrent core
   interface and pass both to the unchanged Gamma.infinite. The current
   composition theorem is inherited from the fixed base, not a new result.

Existing Audit.lean scans every imported first-party declaration. The listed
new lemmas must also be added to the explicit named audit list by the integrator
(common-file ownership), after build verification. 
