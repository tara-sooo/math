# Native-agent Round 31 — exact pair reduction, phase obstructions, and angular balance

**Status.** The remaining problem is still the full-plane-dense, all-three-non-Jordan branch. The results below give exact excluded dense pose families and stronger support constraints; they do not eliminate the general branch or produce a distinct-host dissection.

## Supported fractional allocation

- [Exact single-density reduction](round-31/single_density_reduction.md). After one label is specified, feasibility of the other two is exactly a family of finite cocycle-window inequalities with both endpoint capacities. Explicit Borel lower/upper transfers construct a feasible residual pair when those inequalities hold. For a parallel pair, complete phase-orbit prefix constraints are stronger than row totals.
- [Quantized cap widths and centroid obstruction](round-31/phase_quantized_caps.md). A parallel pair transports along phase classes modulo its horizontal step. This gives an exact phase-count criterion in an omitted-label band and a quantitative lower bound for the third label even without such a band. In a specified near-disk family the lower bound exceeds the centroid capacity, excluding fractional area transport, including strictly covered fully dense regular-host poses.
- [Sharp small-offset and vertical-resonance bounds](round-31/vertical_resonance_and_asymptotic.md). In the near-disk limit with \(\eta+|b|=o(a)\), the required third-label mass is at least \(a(1-o(1))\). A separate resonant Fourier argument excludes concrete strict-solid-cover, full-plane-dense even regular-host poses with \(b=a/4\), outside that small-offset scaling.

## Actual closed bad-orbit structure

- [Invariant-factor degree balance and angular crossings](round-31/invariant_factor_dispersion.md). Source and target masses for each missing-label pattern and for triple contacts agree conditionally on invariant factors, including the focal radius. Both placements obey the quantitative host-sensitive dispersion inequality on the same slices. Infinite-order relative pairs cannot both be universal. A bridgeless two-ended component uses at least two crossings of a finite angular cut, and only labels of nonzero angular exponent pay for crossings.
- [Integer angular sheet coboundary](round-31/angular_sheet_coboundary.md). At almost every focal radius in the rank-one case, the folded difference of source and target sheet counts is a rotation coboundary with an integer-valued \(L^1\) transfer. This gives a precise Fourier small-denominator obstruction, independent of whether triple contact has positive area. The [tangent no-transfer note](round-31/no_tangent_transfer_ac.md) proves that jointly absolutely continuous angular/radius laws have zero tangent opening almost everywhere; this blocks an unjustified identification with the singular D3 laws.

All results in this round are classical. No Lean verification or unconditional three-core exclusion in the remaining dense branch is asserted.

## Second checkpoint: generic return-word and local focal geometry

- [Shortest generic direct return words](round-31/short_generic_return_words.md). The shortest cyclic nonbacktracking symbolic identity has length 22, with a lattice-support paper proof and [exact enumeration replay](round-31/short_return_replay.log). This bounds actual triple-free bad-component circuits, not the full pair-contact block count. A missing bad pair is excluded under a weaker one-sided angular condition.
- [Cyclic stabilizers, separate pivots, and annular gaps](round-31/generic_short_words_and_stabilizers.md). Algebraically independent direct rotations have cyclic point stabilizers; the three original pair pivots belong to distinct actual orbits. Near a finite actual orbit, every infinite neighboring component is confined to a closed nowhere-dense set of radii in normalized charts, despite arbitrary branching. In particular a connected infinite-orbit set cannot accumulate at a finite-orbit point under these generic hypotheses.
- [Multiword trap pruning](round-31/multiword_trap_pruning.md). Finite guards can eliminate forced or coalescing returns, including multigate angular-phase potentials. Quotient angular recurrence forbids nonconstant-radius connected bad subsets, but a polar comb shows why pure circular arcs are not thereby excluded.
