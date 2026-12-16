# Full proper-nondiscrete large-period exclusion: \(d\ge3/40\)

**Exact finite computation, using the previous arithmetic and normal form.** In the square/regular-hexagon proper-nondiscrete lane (undilated hexagon side one), there is no genuine three-core witness with transverse period \(d\ge3/40\). Combine R11's full \(d\ge1/4\) exclusion, R10's horizontal-sided exclusion at all periods, and R11's no-odd-index theorem for vertex-up orientations with the exhaustive additional tests below. No conclusion here is about full-plane-dense relative motions.

## Generic nonhorizontal hexagons

The only new integer-norm range is \(145\le D=J^2+3Y^2\le1600\), where \(d=3/\sqrt D\). R26's [sample and exact convex-cover quotient tests](exact_convex_cover.md) leave exactly 13 signed entries, with distinct magnitudes \((J,|Y|,k)\) when written in the canonical R11 CSV format. They are all tested using the **unchanged exact R11 flux and physical fiber checkers**, which cover both hexagon signs and all four signed center cases for every selected magnitude; covering an extra sign is harmless.

- R11's outward shift flux and closed point cover at resolution 64 with 17 phase checks produce **17,319 outer center boxes** over those 13 entries.
- The physical checker starts from every one of those boxes, retaining all allowed horizontal translations, and uses sampled outward vertical bands, forced holes and relative collisions, and extra 16 phase-band probes. It visits **37,909 boxes** total and reports **zero resolution leaves and zero work-limit remainders** in every entry. These are reasons for outright exclusion over continuous motion boxes, not a sampled set of possible centers or shifts.
- For an exact signed entry list, each phase-box count and all checker results, see [the terminal log](larger_period_results.txt). The rational outer SAT/UNKNOWN results of the earlier solver have not been reinterpreted as actual witnesses; these cases were excluded by the strictly stronger physical checks.

## Symmetric vertex-up nonhorizontal phase

Here \(d=3/m\) with \(m\) a positive even integer by R08/R11. Between the two closed period cutoffs the additional integers are **\(m=14,16,\ldots,40\)**. In period units this shape is given by the same vertex formula as the generic shape, with \(J=m,Y=0\). Include all \(k>0\) satisfying \(12k^4<m^4\). After simultaneous horizontal reflection choosing \((U,k)\) with \(U,k>0\), the vertex-up phase has no separate relative hexagon sign: \(Y=0\) is invariant under reflection about its vertical axis. There are **196** candidate entries across the 14 allowed \(m\)'s, including all at \(m=40\).

The unmodified R24 integer center mask and R25 sample schedule exclude all 196: 187 final runs at 60 points, six at 80, three at 120. Final terminating runs together visit **116,532 boxes** and make **58,364 terminal rejections**, with nothing unresolved. The most demanding replay, \((m,k)=(26,7)\), needed cap 25,000 after the cap 18,000 remainder; it closes at 20,383 visits and 10,192 rejection leaves. In particular this phase check includes all real center and independent shift parameters, not merely selected phase placements. The normally generic sample table remains nonsingular because a vertex-up hexagon has no horizontal sides.

Every phase and equality endpoint at \(d=3/40\) is thus covered. [Replay](verify_larger_period.py) recompiles the existing programs in an isolated temporary directory and checks all counts and terminal statuses; it does not modify any research input. The full transcripts may print in a different group order. The open range left by this result is \(d<3/40\) (also subject to a uniform positive lower bound and several excluded smaller norm bands), not the unrestricted wild problem.
