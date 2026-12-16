# Complete exclusion of the proper-nondiscrete translation closure

**Theorem, with finite exact certificates.** In the compact-piece, reflection-allowed model of Round 01, no two distinct equal-area regular polygons admit a dissection whose total number of interior connected components is at most three and whose relative isometry group has a **proper nondiscrete translation closure**. The final case of this theorem is the regular hexagon/square pair, now exhausted for every real placement and all phase choices. This theorem is not an exclusion of the full-plane-dense translation closure.

## 1. Reduction to the exact integer lists

Round 01 regularizes the compact pieces without increasing the total interior component count, and handles at most two effective moves. Rounds 02 and 04 classify the proper nondiscrete three-motion branch; the only host pairs are triangle/square and square/hexagon. [Round 07](../ROUND-07.md) excludes the whole proper-nondiscrete triangle/square branch. Take the hexagon side to be one in the other pair, with transverse period \(d>0\).

The strict, independently replayed [Round 27 lower bound](../round-27/certificate_small_d.md) gives
\[
                          d>37450/2097152>1/56 .
\]
This is an exclusion on the complete closed real parameter box at the stated outward threshold, not an assumption that a generic candidate has cutoff \(d=1/56\) or an upper-bound sample. For a generic hexagon, R06/R08 give \(d=3/\sqrt N\) with \(N=J^2+3Y^2\), \(0<3|Y|<J\), \(J,Y\in\mathbb Z\) of the same parity. The exact strict test \(37450^2 N<9(2097152)^2\) gives \(N\le28222\). The distinguished square side has one normalized coordinate \(k>0\) integral, the other \(U>0\), and \(12k^4<N^2\). At symmetric vertex-up, R08 and R11 give \(d=3/m\) with even positive \(m\le166\), with \(N=m^2,J=m,Y=0\) and the same \(k\) test. This handles signs separately as specified below. [Round 10](../ROUND-10.md) already excluded the horizontal-sided symmetric hexagon at every period.

## 2. Necessary physical checks in the remaining finite ranges

Use the spine of [Round 27's signed-center reduction](../round-27/direct_cap_lattice_obstruction.md). The normalized maps are \(1,g,h\), with \(g\) direct upward unit step, and \(h\) a reflection in the transverse coordinate with possibly nonzero horizontal shift. In normalized period units let \(c,C\) be the signed source and target center heights, \(x,H\) their half-heights. Both signs cannot be in the order \(c>0>C\). Changing the identity to the other direct label, reflecting vertically and recentering the reflection axis gives the second normalization; with a simultaneous horizontal flip to restore the distinguished square side to \((U,k)\), the centered square and hexagon configurations undergo central inversion, and hence their shapes, including the signed relative orientation, are unchanged. We may thus take \(c\ge -1/2,C\ge0\). The exact upper support bounds then imply
\[
                 C+H=c+x+e_0,\qquad 0\le e_0\le1 .
\]
In the sample mask's parameters \(s=c-C\), \(E=-c-C\) the exact allowed domain is contained in the compact box
\[
 H-x-1\le s\le H-x,\qquad E\ge -H-x,\qquad E\le\min(s+1,-s).
\]
The lower bound uses the nonempty reflected label. The three independent effective horizontal translations need not be bounded numerically: the per-label allowable interval of translations for each tested sample is computed directly. Every genuine dissection gives a simultaneous cover of all these closed endpoint/edge samples in both directions. This remains necessary when seams are wild or of positive area.

The [fixed-shape scalar prefilter](fixed_shape_prefilter.js) uses exactly the Round 27 box contractor and four signed area inequalities, now at certified narrow algebraic shape intervals and with only the real center and \(e_0\) subdivided. It retains all capped or unresolved entries. Its certificate describes only necessary conditions; [the exact vertical example](level_flux_vertical_sharpness.md) shows they can miss a physically impossible orientation.

The [physical verifier](check_interval_norms.py) encloses every fixed-shape vertex, support normal, sample coordinate and affine shift formula by exact integer-rounded intervals at scale \(2^{44}\). It derives each root bound by integer square root and all divisions preserve sign and round outwards. The [C++ checker](interval_center_mask.cpp) uses coefficient interval endpoints on a \(2^{20}\) grid and signed wide integer arithmetic; all true parameters remain in the outward shift intervals at every center rectangle. An endpoint sweep (add starts, record coverage, remove ends) enumerates all maximal possible closed coverage masks for each translation. If no union of one mask per label covers the set of all sampled points in both directions, the whole box is impossible. Subdivision is exhaustive and records every unresolved terminal box. The additional signed-cap, shear, mixed-hole and shoulder contractions in the code are the exact outward substitutions of the R27 inequalities; see [the implementation audit](normalized_masks_audit.md). In particular no real horizontal translation is selected or approximated by a numerical grid of poses.

## 3. An exhaustive, gap-free partition

- **Generic \(N\le144\):** already covered at \(d\ge1/4\) in [Round 11](../ROUND-11.md), including the endpoint.
- **Generic \(145\le N\le1600\):** [Round 26](../round-26/larger_period_completion.md) covered all 2,990 signed entries. **\(1601\le N\le2600\):** [Round 27](../round-27/contiguous_period_extension.md) covered 3,374 signed entries.
- **Generic \(2601\le N\le8000\):** fresh exact full-group tests in four contiguous bands give 6,236, 6,036, 1,002 and 16,904 signed entries, respectively. An older unchanged R25 replay also fully excluded the first band.
- **Generic \(8001\le N\le28222\):** four exact scalar prefilter batches cover 105,661 unsigned entries (all 211,322 signed). They exclude 103,531 unsigned entries without reference to the relative tilt signs. **Every one** of the remaining 2,130 unsigned entries is run through the physical check for **both** signs (4,260 exact final terminal rows). There are no resolution or budget remainders.
- **Symmetric vertex-up:** the even \(m\le12\) cases are the R11 larger-period result. [Round 26](../round-26/larger_period_completion.md) handles even \(14\le m\le40\), and [Round 27](../round-27/contiguous_period_extension.md) handles even \(42\le m\le72\), including the extra verified physical checker for \((58,27)\). The scalar prefilter test for even \(74\le m\le166\) covers all 3,006 entries, of which 240 require physical rechecking; all 240 are then excluded. There is no sign doubling at \(Y=0\).

See the [terminal audits and canonical digests](terminal_cover_audit.jsonl), [prefilter summaries and manifest digests](prefilter_accounting.jsonl) and [standalone replay](reproduce_proper_bulk.sh). Two independent reviewers checked the interval signs, the normalized placement domain, the exact arithmetic cutoff, and the expected arithmetic keys and observed terminal sets. The remaining 4,500 filtered physical entries were also independently rerun with the checker that drops all advanced scalar center contractions, retaining only the simple normalized box and \(E\le\min(s+1,-s)\); every row still terminates with no remainder. This last control is not needed for the logic of the theorem.

There is consequently no proper-nondiscrete witness. The complete discrete exclusion of Round 02 and the all-Jordan/exactly-two-non-Jordan exclusions remain as before. The remaining research target for the unrestricted question is **full-plane-dense relative translations, with all three regularized cores non-Jordan**. The finite verification does not provide a proof for that case and is not a Lean formalization.
