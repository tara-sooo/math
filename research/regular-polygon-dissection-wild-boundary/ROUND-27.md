# Native-agent Round 27 — exact tail caps and continuing period exclusions

**Interim checkpoint, not a complete proof or counterexample.**

- [Tail-cap polygonality and shear bounds](round-27/tame_caps_shear_obstruction.md): where only the two direct maps can act in both margins, a finite telescoping formula determines the actual allocation and makes both tail caps locally polygonal. The exact asymmetric strip bounds follow by one more use of the direct move. In apex-tip slabs, two nested comparisons of sheared sections bound the differences of the host tip slopes after eliminating the horizontal shear.
- [Signed cap and arithmetic restriction](round-27/direct_cap_lattice_obstruction.md): real center normalization, arithmetic exclusion of high opposite-face pairs and a one-label moment constraint. The target return uses the extra \(d\) in the direct-cap threshold to keep its intermediate point in the cap.
- [One-bank bad escape](round-27/one_bank_bad_escape.md): actual generic bad two-owner escape propagates an open bank occupied by one label. The opening can collapse on approaching a triple guard or the true rim, and positive-area limit supports do not inherit a fixed visible bank.
- [Contiguous computational range](round-27/contiguous_period_extension.md): all proper-nondiscrete \(d\ge3/\sqrt{2600}\) excluded, all phases; this includes 3,374 newly excluded signed generic entries and 482 vertex-up entries through \(m=72\), including the separate physical closure of the one sample-mask residual.
- [Original folded verifier replay](round-27/folded_gap_450_replay.txt): the unchanged R06 routine certifies \(d>37283/16777216>1/450\), all phases. Its \(1/400\) run stopped at the fixed-point subdivision cutoff and proves nothing for that proposed bound. Additional continuum cuts and verifications are in progress.

Classical statements and verified finite arithmetic where indicated. No Lean verification, no general exclusion of smaller periods or the full-plane-dense regime.

## Second checkpoint

- [Audited scalar continuum certificate](round-27/certificate_small_d.md): **\(d>37450/2097152>1/56\)** for every proper-nondiscrete regular hexagon/square candidate, without enumerating angles or centers. New shear comparisons, reflected-hole and cap tests are combined with exact outward signed area bands. The \(1/64\) control replay matched across two executions. The stronger \(1/56\) run closed all 984,920 terminal boxes; attempted \(1/52,1/48\) runs at the recorded cap did not finish and carry no exclusion. Generic arithmetic shrinks to \(D\le28222\), plus the symmetric vertex-up bound.
- [Normal spray](round-27/escaping_normal_spray.md) and [tangent-ball reach](round-27/escaping_tangent_ball_reach.md): on the bivalent actual escaping germ families, maximal one-bank openings (and larger tangent reaches) are summable at almost every ray, with **no restriction** on angular group or projected rank. The disjointness mechanism is unique nearest-frontier projection, and record guard bottlenecks approach a third closed owner or the true rim. It does not forbid such degenerating escape.
