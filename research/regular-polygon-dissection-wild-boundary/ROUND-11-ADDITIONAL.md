# Native Round 11 addendum: verified period bands, angular masks, and line tails

The previous [follow-up](ROUND-11-FOLLOWUP.md) proves the cutoff at \(d\ge1/12\) and the global exactly-two-wild exclusion remains in [Round 11](ROUND-11.md). Here the proper-nondiscrete parameter \(d\) is still measured with unit hexagon side length. None of the following proves the unrestricted theorem or provides a dissection.

## 1. Proper-nondiscrete exclusion for d ≥ 1/24

Twelve further adjacent bands \(1/n\le d<1/(n-1)\), \(n=13,\ldots,24\), were tested with the same exact integer program [extend_band.py](round-11/extend_band.py). Each has zero remaining geometry and zero residual box. The center pass was sharded over disjoint lists of geometries, with per-shard coverage checks before the results were merged. "Physical" below includes all necessary replays of still-retained five-coordinate boxes; there is no discarded budget residue.

| n | exact R8 generator | horizontal (R10) | odd vertex-up (R11) | center-only excluded | physical exclusion |
|---:|---:|---:|---:|---:|---:|
|13|430|39|39|339|13|
|14|492|43|22|418|9|
|15|458|23|47|384|4|
|16|637|49|25|559|4|
|17|680|52|53|571|4|
|18|803|55|28|713|7|
|19|763|29|59|667|8|
|20|955|61|31|854|9|
|21|1,073|65|65|940|3|
|22|1,094|69|34|988|3|
|23|1,178|36|72|1,067|3|
|24|1,349|75|38|1,233|3|
|combined|9,912|596|513|8,733|70|

Reproduce using a separate fresh output directory for each n:

    python3 round-11/extend_band.py 24 /path/to/empty-output --jobs 4

[Executed summaries](round-11/verification_period_bands_13_24.txt). Together with R7, R10, Round 11 and the earlier eight bands, this excludes the entire proper-nondiscrete region \(d\ge1/24\), without any extra smoothness or null-boundary requirement.

## 2. More small-period angular exclusions

The following masks concern **continuous** center/orientation boxes over a period upper bound, not a sample of the integer geometry list. They reuse the pinned R8 interval CDF code and older certified mask at \(1/500\).

- When the actual upward step is \(0<d\le D\), a source interval \([l,r]\) can only go to \([l,r+D]\cup[-r,-l]\). The inverse image of a target interval is contained in \([l-D,r]\cup[-r,-l]\). Therefore strict violations of the corresponding area Hall inequalities are valid for the full band. The implementation uses R8's triangle-height coupling and at most two target intervals; it allows all four possible signed center choices. Threshold 6 in probability-scale integer units covers the sum of the endpoint-rounding errors.
- For folded CDF bounds one can also evaluate at the **configuration-dependent radius** \(r=c_H+\ell\), where \(c_H,c_Q\ge0\) are absolute center heights, \(z=c_Q-c_H\), and \(\ell\ge0\) is fixed. In centered coordinates the source band is \([-2c_H-\ell,\ell]\), the target band is \([-2c_H-\ell-z,\ell-z]\). Enlarging the radius by \(D\) expands each band by \(D\) at both ends. This cancels the common center at the positive endpoints. Interval bounds use the source's contracted interval for a lower bound and the target's expanded interval for an upper bound, shifting endpoints outward by the R8 height uncertainty; they apply to every actual value in the parameter box. A comparison of two such bands uses margin 4. No numerical optimization or tolerance is a soundness step.
- Bisections use closed boxes and keep every unresolved or work-limited cell. At \(D=1/512\), the first scan excluded 1,464 of 1,536 angular bins; the anchored replay and union leave only 35. Replaying at \(D=1/768\) leaves 26. The masks are therefore exclusions, **not a global new positive lower bound** on d. A retained angle cell is not asserted feasible.
- Applying both masks with the original R8 compressed count changes its generic upper list from 665,285,379 to **124,169,212**, an 81.3% reduction before the new large-period cutoff. Including the odd vertex-up exclusion, both new masks, and \(d<1/24\), the combined proper-nondiscrete outer list has **439,299 vertex-up** and **124,160,397 generic** unsigned geometries (total **124,599,696**). This is an upper list, not a success rate or a count of physical motions.

Source and archived certificates: [small_gap.cpp](round-11/small_gap.cpp), [512 base](round-11/small_gap_mask512_base.csv), [512 final](round-11/small_gap_mask512.csv), [768 final](round-11/small_gap_mask768.csv), [combined output](round-11/small_gap_counts.txt), and [stage-combined remaining count](round-11/remaining_stream_bound.txt). Reproduce using [reproduce_small_gap.py](round-11/reproduce_small_gap.py), then [remaining_stream_bound.py](round-11/remaining_stream_bound.py). The stage-512 prefix simply specifies which earlier proved cells were reused by the replay; it is not an extra geometric restriction. Every archived 32×48 grid is complete.

## 3. Partial full-density results, and what is still missing

- [Rank-two line-tail bound](round-11/rank_two_line_tail.md). For a finite orthogonal image and an actual line orbit whose normal translation projection has rank at most two, the capacity summed over the first \(N\) word layers is bounded asymptotically by \(N\) times a constant times the planar area of the compact carrier. This is obtained by irrational equidistribution and rectangular outer approximation. D3 then eliminates escaping ray mass on such an orbit if the complementary pair has finite order and the chosen boundary has zero planar area; finite arclength is unnecessary. In the aligned finite-linear q=5,8,10,12 subfamily, the LINE-SCALE contradiction excludes nonexceptional regular pairs under the specified null-area/finite-order hypotheses. Arbitrary positive-area wild boundaries are **not** excluded. The note also exhibits a finite-linear dense actual group with a local all-three-label identity-return circuit, to distinguish group-only arguments from global geometric realizability.
- [Optional finite-overlay chart extension](round-11/finite_overlay_chart_candidate.md) records a candidate under a genuinely finite embedded joint overlay or an explicit simultaneous equivariant chart. No theorem that local connectivity implies this overlay is asserted. The proved local-polygonal cutoff, finite-holonomy rim cutoff, and their requirements remain those in the earlier follow-up.
- Unrestricted work is still needed in the small-period proper-nondiscrete range and in the full-plane-dense all-three-non-Jordan range. Without triple bad points, the unresolved case requires multiple nonpolygonal third contacts in the same local template unless one of the earlier pruning criteria already applies. Triple bad points can branch and are not covered by the finite-circuit lemmas. There is no new Lean kernel verification, and no actual noncongruent-host dissection witness.

A separate floating-point [diagnostic script](round-11/explore_folded_quantiles.py) returned sampled folded quantile distance about 0.00238831 near angles 0.10507 and 0.30014 radians. This is neither a certified minimum nor part of an exclusion proof. It only motivated the size of the verified interval tests.
