# Round 37 handoff · 2026-12-22 UTC

**Base:** `1e353e975ed663bbdc90268e503db0359080e9ed`; branch `research/regular-polygon-dissection-wild-native-round-37`. Root index: [ROUND-37.md](../ROUND-37.md). The two previous tips were identical at the restart. Read [the Round 36 research audit](../round-36/strategy_audit.md) for exactly what was and was not settled.

## Verified state at restart

The unrestricted triangle vs. regular m for every m ≥ 5 has been excluded by the parent work. The triangle–square and the family with both counts ≥ 4 are open. No complete Lean proof exists. In particular a three-motion fractional transport, if found, would *not* produce three connected open pieces, nor would passing a finite probe test establish a fractional transport.

## Current native work

* Square incidence: normalize to side 1, triangle altitude 3^(1/4) and side 2·3^(-1/4). Do not erase the opposite triangle side on the basis of a false altitude-vs-diameter inequality. Distinguish (i) a cone vertex on the square boundary from (ii) real ownership by its closure.
* Square transport: certified pose pruning and genuine positive-open Hall deficits, in particular unrestricted interior images of the three triangle tips. Any use of planar connected-material separation must be labelled actual-core-only.
* Square topology: two endpoint labels cover their entire source side, and admit a single closed boundary switch; this does not imply the third closed material never touches that side. The independent auditor checked the underlying crosscut argument. A dedicated statement/proof will be added, as will the identification of possible opposite-side contact.
* General defect: retain physical bad components, stabilize the quantifiers of the dyadic proof, and do not conflate the zero-defect alternative with the nonzero case.
* Lead/independent-audit connection: combining R7 one-sided closed-bad separation with R34 no-triple normalization forces every closed-bad pair to intersect on each tag. Tame sector germs at two accessible true-rim endpoints cannot separate the remaining materials; this is a stronger application than the known closed-pair nonseparation. The independent auditor checked this derivation. Scope and proof to be saved separately.

Next resume: read latest branch files, update this handoff with pinned proof files and actual checker completion. The original all-pairs lower bound is not obtained by any of these reductions and remains the objective.