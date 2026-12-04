# ζ handoff (R3 §7)

Base: `eeaed35f54fcd36611679311caf10c5d21db2c18`.
No shared statement, common finite contracts or dependency pins are modified.

## Delta-facing interface (independent of events)

`CurvedDudeney.Zeta.projection_contradiction_cycles` accepts a real subfield K,
B outside K, sqrt(3) in K, three closed oriented edge occurrence lists,
K-affine transports with determinant ±1, and two `EdgeRewrite`
certificates from the piece lists to the exterior triangle/square lists.
No Half, Anchor, ConnectedGroups, metric, embedding or finite enumeration
is used.  The proof extends the zero map on K·1, projects coordinates,
cancels translation in the closed cycles, compensates reflection by
reversing traversal, and compares the resulting exterior determinants.

`projection_contradiction_diagram` attaches this to the actual
`RetainedDiagram` via `ActualProjection`.  Raw-incidence proofs must
establish the two rewrite certificates from the *same* retained diagram.
Coordinate coincidence is not tag identity. List positions preserve
edge occurrence multiplicity. A `flat` rewrite requires `FlatOver`
and must come from a genuine straight pass or exterior side, not merely
a virtual vertex whose apparent angle is pi.

## Field and phase

`Zeta/Field.lean`: Eisenstein at 3, the minimal polynomial and nonreal
conjugate of the positive fourth root, real cyclotomic subfield via the
complex cyclotomic extension, conjugation and abelian Galois group,
rational sine/cosine membership.

`Zeta/Phase.lean`: lifted phase relations in units of pi, sign-preserving
composition along the actual `EdgePath` and `pathSlots`,
Half/Anchor/ConnectedGroups rationality, the three mixed-handed chart
actions and recovery of rational motion angles.

## Open geometry proof obligations

The current fixed shared types do not carry enough information to
construct all these certificates directly.  Remaining:
- Prove positive-boundary slot orientation and overlap/congruence
  determinant parity on the actual diagram; obtain mixed handedness
  from Anchor and construct actual ray lifts and the chart data.
- Identify the actual run and exterior group phases and rational
  offsets, derive the chart shifts from horizontal exterior directions,
  and derive genuine pass directions and actual motion columns.
- Construct the oriented raw incidence refinements and both rewrite
  certificates, preserving intrinsic IDs, owner labels and actual/virtual
  sites. Do not assume a simple projected polygon.
- Provide Delta coverage and Epsilon finite claim in the common interface.

`eventContradiction_of_bridges` and `eventContradiction_of_actual` are
conditional composition theorems, not unconditional proofs of
`EventContradiction`. The existing `Zeta.finite` composes an actual
event contradiction with coverage and the finite claim.

## Verification

Known fully successful pinned Lean build + first-party axiom audit:
`5a811dd998137b84fe3a33ef18a5a618e4726618`,
[run 47282972164](https://github.com/tara-sooo/math/actions/runs/47282972164),
946 declarations. Subsequent work is tracked by the workflow runs of
their exact commits; do not infer a successful audit of a later commit
from this earlier result.


## Round two — implementation checkpoint (2026-12-04)

Fixed integration base: `952f0374fccf760e4f55b4827eb86d8782cd85cc`.
Working branch: `research/dudeney-curved-formalization-r2-zeta`.
New implementation: `CurvedDudeney/Zeta/RoundTwoImpl.lean`.
The root import, dedicated CI build command and explicit Audit entries include
this module. Statement, common contracts, ProjectionAPI, TaggedProjection,
and dependency pins are unchanged.

Implementation chain (not a claim of a completed CI pass):
- `slotRay`, `pathRay_step`: actual placed endpoint differences, nonzero
  rays, inverse linear isometry on the target-to-source step and unchanged
  rays at nonfixed overlap matches.
- `GeneratorPlan.rowGroup`, `same_group_placement`,
  `same_group_path_mod_four`: row/group relationships from the relational
  generator plan and actual internal run/outer row witnesses.
- `physicalPhase`, `physicalPhase_motion`, `motion_mem_of_rational`:
  angular action modulo two in pi units, derived from the original motion's
  linear columns and determinant; rational actual motion angles give
  real-cyclotomic coefficients.
- `path_weight`, `same_group_pathHand`, `anchor_mixed`: track congruence
  determinant and overlap reversal independently of the terminal pairing bit,
  under the explicit local orientation identities `OrientedIncidence`.
- `MixedMotions.steps`, `ChartLeafData.toActual`,
  `groupOffset_exists`, `chartLeafData`: actual mixed chart, exterior base
  phases and internal run representatives, rational offsets, leaf slot
  equation and existing Half/Anchor/ConnectedGroups rationality theorem.
- `ChartLeafData.control`: physical chart rationality gives motion
  coefficients and pass directions through the actual carrier/leaf link.

### Integration boundary and outstanding proofs

The new declarations named `certifiedPhaseData`, `certifiedProjectionData`
and `certifiedEvent` have **additional explicit proof arguments**. They are
not finished inhabitants of the unconditional round-two target types.

```lean
Zeta.certifiedPhaseData (P : Zeta.PhysicalIncidenceProvider) :
    CertifiedPhaseData
Zeta.certifiedProjectionData (R : Zeta.RealizationProvider)
    (P : Zeta.ProjectionProvider) : CertifiedProjectionData
Zeta.certifiedEvent (H : Zeta.PhysicalIncidenceProvider)
    (R : Zeta.RealizationProvider) (P : Zeta.ProjectionProvider) :
    CertifiedEventContradiction
Zeta.certifiedEvent_of_incidence (H : Zeta.PhysicalIncidenceProvider)
    (P : Zeta.ProjectionProvider) : CertifiedEventContradiction
```

`ProjectionProvider` has exactly the event-free Delta provenance input/output
shape. Neither Events nor the Epsilon finite claim nor coverage is required
by that provider or by the independent projection contradiction.

Remaining geometric obligations (not discharged by a record declaration):
1. Establish `OrientedIncidence.motion/twin/leaf` on the same certified
   witness: positive boundary traversal under motion, reversed traversal on
   an overlap, and alignment of the encoded leaf start slot.
2. Establish `ExteriorAligned`: positive proportionality of the actual
   encoded source leaf vectors on equal exterior rows, not just their
   collinearity. This supplies Half's equal rational offset.
3. Establish `PassLeafLink`: each genuine pass carrier is parallel to an
   actual leaf of the same placement. The existing carrier provenance and
   `leavesSelected` alone do not give this direction link directly.

The current shared `CertifiedProjectionData` quantifies over **every**
`ActualLeafPhases W.witness`. Its `RaySteps.ray` is not required to be
the angle of an actual slot difference; even the leaf relation permits
integer multiples of delta. Thus the physical construction of one phase
certificate does not prove that an arbitrary certificate has that
realization. `PhaseRealization`/`RealizationProvider` expose this extra
obligation rather than silently treating abstract labels as physical
angles. The direct `certifiedEvent_of_incidence` composition avoids
universal realization by retaining the very same constructed physical
certificate. Integration proposal: strengthen the shared phase certificate
with physical realization or let the projection bridge consume the
constructed physical certificate; review jointly before changing shared
types. No such common-type change is made here.

### Round-two verification status

Initial dedicated runs compiled against the pinned environment but failed
at implementation elaboration/lint diagnostics, e.g.
[47350376147](https://github.com/tara-sooo/math/actions/runs/47350376147),
[47350748378](https://github.com/tara-sooo/math/actions/runs/47350748378),
[47351064596](https://github.com/tara-sooo/math/actions/runs/47351064596),
[47351491997](https://github.com/tara-sooo/math/actions/runs/47351491997),
[47351683185](https://github.com/tara-sooo/math/actions/runs/47351683185),
[47352088760](https://github.com/tara-sooo/math/actions/runs/47352088760).
Recorded diagnostics were addressed in subsequent commits. Later additions
and fixes require the exact-commit CI result; no successful full round-two
build or axiom audit is asserted at this checkpoint. The older round-one
success above is not a certificate for this new module.
