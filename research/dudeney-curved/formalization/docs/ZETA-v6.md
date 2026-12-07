# ζ — v6 research checkpoint

Base: `3ddf1c523f5dfb93fac3f038b72909775ff32b9e`.
Paper: `6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f`, enumeration-free-independent, §§6–9.
Branch: `research/dudeney-curved-formalization-v6-zeta`.

## Verified inherited work

The v5 dedicated CI [47761076114](https://github.com/tara-sooo/math/actions/runs/47761076114) succeeded, including compilation of EndpointCycles, Mixed, Terminal and SideBalance, and the 36-root transitive axiom and dependency audit. Those modules are included in the v6 base. They are retained unchanged.

## New proof scripts

- Inventory.lean: actual endpoint-class fibre counts, source/target tip totals, tree boundary identification; identity angle deficit inequality `12+4*t+3*s ≤ 6*(t+s+f+g)` and its global sum; connection to the v5 mixed lower bound; seven-pair singleton and terminal data conditional on the actual SevenRigidity record.
- AngleResidue.lean: actual exterior vertices on the frontier, signed outer angle in units of π/6, the integral class-angle bracket and identity residue; mixed count equality from the actual mixed data.
- TerminalCapacity.lean: two-class capacity, unique triple of a positive odd inventory, Y/H tip bound from the global actual branch budget, seven-pair tree support and the unique triple-flat class.
- CrossFlux.lean: signed class-valued boundary flux under reversed pairing; the internal pairs cancel; the source cross intervals have zero total flux for every integer class potential; a unique cross interval has equal endpoint classes.
- LengthBudget.lean: a < 3/2, actual total source/target side lengths 6 and 4a, and existence of a triangle–triangle pair by positive length capacity.

These are 44 new named theorem scripts, not 44 kernel-verified results yet. The dedicated workflow compiles the complete import chain and checks 80 audit roots (36 inherited + 44 new), allowing only propext, Classical.choice, Quot.sound and checking transitive declaration/proof dependencies for forbidden legacy paths. CI: [47800404847](https://github.com/tara-sooo/math/actions/runs/47800404847). The earlier runs were superseded by source updates. Record the actual successful audit here when available.

## Provider obligations

| Exact provider | Progress | Remaining obligation |
| --- | --- | --- |
| certifiedMixedInfinite | Actual identity residue, deficit upper and mixed lower are connected in mixed_exact_actual | Equality inventories and fixed-reflection-side geometric length contradiction |
| certifiedPreservingCount | v5 endpoint permutation correspondence | Transposition cycle count upper/parity and extremal localization |
| certifiedMaximalCountExclusion | v5 length balance, new inventory and capacity lemmas | Charge/length contradiction from maximal localization |
| certifiedTerminalData | seven_terminalData with actual SevenRigidity; YH_tip_bound_of_branch_budget; v5 original singleton exclusions | Six-pair singleton existence; supply actual global branch bound from γ where required |
| sixPairCases | Cross flux, actual length capacity and existing endpoint/singleton lemmas | All three degree branches |
| sevenPairCases | Unique triple-flat class, cross flux and length capacity | No-full, one-full, and both two-full branches |

No exact provider is claimed completed in this checkpoint. The seven-pair terminal lemma is a conditional result with the actual shared rigidity data, not a replacement of the provider's exact type.

## Structural compression

1. The weighted deficit inequality sums all endpoint classes directly, with no list of partitions or candidate models.
2. The Y/H bound uses the leaf equations and combined branch/split budget. With all four S tips in Y/H, the branch-plus-split count is at least five, whereas the actual budget and the two-added-unsplit theorem give at most four.
3. Positive odd inventories of total cardinality plus two have a unique triple entry. In the seven-pair half-turn case this rules out two different classes each requiring at least two flat vertices.
4. The cross-flux identity is a general signed cancellation theorem on endpoint classes, not a case table. It yields the single-cross rule of §9.2 directly.
5. The perimeter argument forces an actual T–T pair from 6 > 4a without selecting a model.

## Shared API proposals (not implemented as shared assumptions)

- γ: derive the actual total branch bound `(∑ q : Fin A.corners.count, (A.corners.branches q .source + A.corners.branches q .target)) ≤ 8 - (A.exterior.jT + A.exterior.jS)` from the shared incidence geometry. This supplies the explicit input of YH_tip_bound_of_branch_budget.
- γ: derive the side-order successor rule for interior flat starts, e.g. `∀ i, ¬ A.exterior.tip (A.exterior.next i) → A.exterior.side (A.exterior.next i) = A.exterior.side i`, and the full-side endpoint rule `∀ r i, A.exterior.side i = r → A.exterior.sideDegree r = 1 → A.exterior.tip i ∧ A.exterior.tip (A.exterior.next i)`. These are geometry/side-order statements, needed to turn interval capacity into the terminal exclusions. In particular verify the side-order boundary convention and the endpoint disjointness of different full square sides under unsplit tips using η's geometry.
- δ/γ: connect actual exterior successor endpoint differences to the directed tangent and to the linear part of the return word in the aligned coordinates, using the existing MotionWords/path transport results. This is the missing geometric bridge for the fixed-reflection argument. The target is an equality of actual directed interval displacement vectors after applying the return isometry, with its orientation sign proved from the actual pairing.

No shared type, other-role file, dependency pin, or prior branch has been changed. No finite model generation, candidate table, custom axiom, or unfinished proof placeholder is introduced.

## CI repair 1

Run [47800404847](https://github.com/tara-sooo/math/actions/runs/47800404847) successfully compiled the inherited ζ modules, and passed pin and policy checks. Inventory failed at lines 46, 67, 141, 172, 324 and 326: filter decidability mismatch, explicit membership elaboration, unused named premise, natural-number sum normalization, and summation binder scope (with a consequential unused simp argument). Repair `ef35bb05ac23308ce360a520cf01ed898b47bf15` proves the filter-cardinality equalities by extensional membership, uses a separate membership goal for positivity, preserves the premise with an underscore name, isolates the constant natural-number sum and parenthesizes the full summand. Theorem propositions and linter settings are unchanged. Remote source readback matched. Revalidation [47804989917](https://github.com/tara-sooo/math/actions/runs/47804989917) is running at last observation; the new modules and 80-root audit have not yet completed successfully.

## CI repair 2

Run [47804989917](https://github.com/tara-sooo/math/actions/runs/47804989917) passed the pin and policy checks and compiled the inherited ζ modules. All previous Inventory diagnostics were resolved. The only remaining diagnostic was an unreachable `omega` at Inventory.lean:336 because `simp [Finset.sum_add_distrib]` closed the goal. Repair `3a8fa70613229d8f7f650ce3fa330cb895e15188` removes exactly the redundant `<;> omega`, preserving all theorem propositions and linter settings. Remote source readback matched. Revalidation [47808738678](https://github.com/tara-sooo/math/actions/runs/47808738678) is running at last observation; full new-module compilation and the 80-root audit remain unconfirmed.
