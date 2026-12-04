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
