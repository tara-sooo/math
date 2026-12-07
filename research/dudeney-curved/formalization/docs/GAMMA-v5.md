# γ — v5 enumeration-free formalization: implementation checkpoint

Base: `1c62850814f7c3e4ee95d5e7e7353588159b62f1` (fixed shared v5).
Paper: `6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f`,
`enumeration-free-independent/COMPRESSED-PROOF.md`, `AUDIT.md`, `LEAN-PLAN.md`.
Scope: `docs/ROLES.md`, γ. Work is on
`research/dudeney-curved-formalization-v5-gamma` only.

## Implemented proof source

All new Lean modules are under `CurvedDudeney/Gamma/EnumerationFree/`.

| Module | Main proof content |
|---|---|
| `FiniteStage.lean` | Actual endpoint transport under alternating congruence/overlap paths, complementary endpoint bits, chord length invariance; integral corner charge congruence and leaf equation; seven-pair arithmetic and branch capacity. |
| `PassPaths.lean` | No repeated state in a first-stop alternating path on an arbitrary state type, closure under both involutions, exact finite union of pass paths; actual carrier congruence involution and its relation, overlap symmetry, construction of `OpenItinerary` from a finite first stop and explicit overlap data. |
| `SevenCapacity.lean` | General finite-index branch/cut capacity argument deriving unsplit square corners and the full 3/2/2 tip distribution for seven pairs; injection of actual added exterior vertices into exterior cuts; two added vertices force unsplit; bound of two full square sides from exclusion of consecutive full sides. |
| `SevenRigidity.lean` | Actual fibre counting, one tip per side, source/square tip totals, split and cut totals, concentration of triangle tips, cut-to-branch property, construction of all fields of `SevenRigidity Q` with two explicit geometric premises. |

The proof of `seven_component_distribution` is independent of the underlying
geometry and index size; it permits invisible rank-one components.
It uses the actual leaf identity, even square-tip counts, global branch
capacity, and the cut-to-branch implication. If a component or two
components exhaust the branch budget, all cuts are supported there.
This rules out a split tip, square tips in the triangle tree, and square
tips in a rank-one component, leaving two distinct two-tip trees.
No candidate profile list or old finite-model generator is used.

The finite-path lemmas do not assume a finite carrier point space. Only
the given first-stop paths and their starting set are finite.
They complement the prior Delta alternating-walk lemmas. The prior γ
actual-normal-cut, endpoint flags and word transport results were inspected;
the old recurrence/circular route is not a prerequisite of these new proofs.

## Provider status / remaining obligations

- `Gamma.certifiedSynchronization : EF.CertifiedSynchronization`:
  not yet supplied. Construct ordinary carrier overlap as an involution with
  exactly the pass/exterior fixed points; prove existence of a finite first
  stop from each pass (not from finiteness of the point space), using the paper's
  measure/return and geometric exclusion arguments. Prove pass bound and
  exterior termination parity; construct `PassCuts`, actual cut-induced
  refinement and retained diagram with all geometric equalities.
  The finite path and saturation arguments are implemented separately.
- `Gamma.certifiedExterior : EF.CertifiedExterior`: not yet supplied.
  Construct actual ordered exterior intervals from the synchronized diagram,
  exact side assignment, occurrence pairing, positive length, perimeter
  totals, and the exterior count/budget inequalities. Endpoint transport,
  chord length preservation and exterior cut count consequences are implemented.
- `Gamma.certifiedCornerRanks : EF.CertifiedCornerRanks`: not yet supplied.
  Construct actual components and endpoint classes, degree/rank bounds,
  the triangle-tip tree, cut-to-branch property and angle/leaf balances.
  Integral arithmetic consequences and actual component counting are implemented.
- `Gamma.certifiedSevenRigidity : EF.CertifiedSevenRigidity`: not yet supplied
  unconditionally. `seven_rigidity_of_branch_bound` constructs the exact
  shared `SevenRigidity Q` record from `ExteriorBudget E`,
  `CornerBalances C`, `EndpointClasses C`, `E.m=7`, and two remaining
  geometric facts:
  1. the sum of the source and target degree-three site counts over all
     components is at most `8-(E.jT+E.jS)`;
  2. if `E.splitS=0`, consecutive full square sides cannot coexist.
     This should follow from the unsplit common corner and the independent
     geometric exclusion of opposite square corners in one piece (η).
  These premises are local theorem arguments, not new axioms or changes to
  the shared API. Once they are derived, the seven-pair adapter supplies the
  provider without another profile case split.

Dependencies: fixed RoundFive shared contracts, Mathlib and Lean at the
locked versions, existing Delta alternating walk, and the geometric inputs
above. No other role's source or shared definition is modified.
No shared API change is proposed in this checkpoint.

## CI and audit

Common base verified by dedicated run
[47735329058](https://github.com/tara-sooo/math/actions/runs/47735329058).
The new role-only workflow is
`.github/workflows/dudeney-curved-formalization-v5-gamma.yml`.
It checks pinned inputs and source policy, builds the two role roots,
runs `Gamma/EnumerationFree/Audit.lean` (named theorem axiom output and
transitive first-party axiom audit), and runs the shared enumeration-free
dependency audit. The allowed Lean axioms are the standard
`propext`, `Classical.choice`, and `Quot.sound`.

First dedicated run [47744092623](https://github.com/tara-sooo/math/actions/runs/47744092623)
failed in the latter part of FiniteStage after the pin and policy checks
passed; diagnostics were binder/parser conflicts in the arithmetic lemmas.
The preceding transport and integral arithmetic declarations emitted no
errors in that run. Renamed the conflicting binders in
`fcb0008b0507ff38e67d1fcd065f865226a40a59` and
`3a746517ac56b4e22e04dce309886a20f3e56bec`.
The complete four-module code snapshot is
`1493e0b22921f496a6ee597733f97baf65c682c8`;
its dedicated run [47745452513](https://github.com/tara-sooo/math/actions/runs/47745452513)
was queued when this checkpoint was written. The new proof sources and
workflow were read back from GitHub after each write. Full γ build and
transitive audit have **not yet been confirmed successful**. No local Lean
installation is available in the execution environment.

Status: partial implementation; proof source saved, kernel validation
pending. Do not treat the four role providers or the entire γ task as closed.

### CI repair — 2026-12-07 JST

Run [47745452513/job 146397173227](https://github.com/tara-sooo/math/actions/runs/47745452513/job/146397173227)
passed the dependency, pin and source-policy steps, but failed in
FiniteStage.lean at 132:22, 140:38 and 155:45. All three errors are
at comparisons ending in `≤s`. At pinned Mathlib revision
`905b95818eb32af7874a58b427f50c1711a5e96c`,
[Graph/Subgraph.lean](https://github.com/leanprover-community/mathlib4/blob/905b95818eb32af7874a58b427f50c1711a5e96c/Mathlib/Combinatorics/Graph/Subgraph.lean)
defines the token `≤s` for Graph.IsSpanningSubgraph; renaming the
preceding identifier alone does not separate the tokens.
Inserted spaces around comparison operators in all four γ proof modules,
without changing mathematical statements or tactics. Code commits:
`00c0988d2131d53b9ac8d99a6ca6a5e9ca8df69c`,
`2804637749d4962f0db7fdf184a779a6441cd431`,
`f02048dc52d14033e979a99ad15d5e3ddbdf421f`,
`ec704809da0e28cc29e3baa7e8d9667c88618e69`.
All four remote readbacks matched. New dedicated run
[47750523927](https://github.com/tara-sooo/math/actions/runs/47750523927)
has passed fixed dependency retrieval and pin/source-policy checks,
and is compiling the role roots as of this observation.
Full build and axiom audit are still pending.

### CI repair — first-stop hypotheses and finite cardinality (2026-12-07 JST)

Run [47750523927/job 146402072426](https://github.com/tara-sooo/math/actions/runs/47750523927/job/146402072426)
completed failure at 13:48 JST. All fixed inputs and source-policy checks passed.
The entire `FiniteStage.lean` compiled successfully (8837/8840).
`PassPaths.lean` failed because the section hypotheses hC/hI occurred
only in the proof bodies, so Lean omitted them from declaration contexts;
the later argument mismatches were cascading errors. Made the requisite
involution hypotheses explicit in the five theorem signatures, including
the recursive call, in `1c45586e043b9384f12f8ea69d256f4580b0dd13`.
`SevenCapacity.lean` had exactly one error at line 220, the coercion
between subtype cardinality and Finset cardinality for the full-side
bound. Rewrote the cardinalities before unfolding the local Finset,
using `Fintype.card_coe A` and `Fintype.card_fin`, in
`509bf8874bed87b0c8f0f0f7d0f8d03a6665a81d`.
The general seven-pair distribution proof emitted no errors. Neither
mathematical result nor geometric assumptions were weakened.
Both source readbacks matched. New run
[47751968334](https://github.com/tara-sooo/math/actions/runs/47751968334)
is in progress. SevenRigidity has not yet compiled; both audits pending.

### CI repair — extensional finite-set counts (2026-12-07 JST)

Run [47751968334/job 146406668102](https://github.com/tara-sooo/math/actions/runs/47751968334/job/146406668102)
completed failure at 13:59 JST. Pin and source-policy checks passed.
The full `FiniteStage`, `PassPaths` and `SevenCapacity` modules compiled
successfully (8837–8839/8840), including the general component-distribution
proof and first-stop closure proofs. Only `SevenRigidity` failed, at
lines 43, 107, 125, 136, 152, 170, 178, 179, 194, 213, 219 and 251.
Most diagnostics concerned different decidability instances in filtered
finite sets and the conditional triangle-tip count. The square-side
bijection also needed an explicit natural-number goal before omega.
Commit `b0eb99e24a355f785847cd231b5a9c1a924d2939` replaces the
fragile definitional equalities by extensional membership and cardinality
proofs, uses simplification on the actual filter membership hypotheses,
and proves the conditional count by cases on component equality.
No geometric premises or theorem statements were weakened.
Exact remote readback matched. Dedicated run
[47753540368](https://github.com/tara-sooo/math/actions/runs/47753540368)
is in progress; SevenRigidity and the two audits remain unconfirmed.

### CI repair — associativity at the rigidity adapter (2026-12-07 JST)

Run [47753540368/job 146411638508](https://github.com/tara-sooo/math/actions/runs/47753540368/job/146411638508)
completed failure at 14:11 JST. FiniteStage, PassPaths and SevenCapacity
again compiled successfully. All previously reported decidability and
counting errors disappeared; the sole reported error was at
SevenRigidity.lean:286:6, where `corner_leaf_nat K` used
`t+s+KT+KS` instead of `t+s+(KT+KS)`.
Commit `ca9ba14b1cd61ccdf37f87699cf0ee0dbe5eca2e` supplies the same
lemma through `simpa only [Nat.add_assoc]`. Exact remote readback
matched. No theorem statements, geometric assumptions or pinned
inputs changed. New dedicated run
[47755297145](https://github.com/tara-sooo/math/actions/runs/47755297145)
was queued at observation; complete build and both audits remain
unconfirmed.
