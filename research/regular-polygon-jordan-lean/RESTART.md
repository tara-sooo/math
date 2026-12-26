# Curved Jordan four-piece lower bound: restart here

> Historical checkpoint from 25 December. The [completed theorem and replay](README.md)
> and [final verification record](PROGRESS-06.md) supersede the status below.

Dedicated branch: `research/regular-polygon-jordan-lean-20261225`. Base: `7c81e7f8259201c8be2b99eb5747b91df483d434`. Do not change production, the previous compact-piece branches, or the older Dudeney checkouts. The archived notes below describe the starting point.

## Exact target
CORE-J3 of [the fixed proof](../regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md): for every pair of distinct side counts, positive equal-area regular polygons cannot be partitioned compatibly into fewer than four nonempty closed Jordan disks. Exact closed covers, disjoint ambient interiors on both sides, separately chosen plane isometries (including independent reflections). Curve boundaries need not have zero area, finite length, or tangents. CORE-FILL and unrestricted compact pieces are not prerequisites or current tasks.

## Work lanes, 2026-12-25
- Lead: target statement in the existing geometric vocabulary, exact-three reduction and integration/build. Use only standard Lean axioms and report declarations that really kernel-check.
- Physical topology: start with the existing `CurvedDudeney.Alpha.twoCuts_of_partition` on a general Jordan host; extend actual junction budgets and finite-return extraction.
- Polygonalization: produce compatible polygonal replacements from the original physical maps; the single-placement `Schoenflies.Graph.polygonal_redrawing` alone would not be sufficient.
- Defect arithmetic: use the negative-Euler branch directly. With no negative component the paper's §§4–5 suffice for the reduction to polygonal E; for the target one need not prove the stronger all-k bound first. Independent small-ledger computations are not yet Lean proofs.
- External polygonal E: fixed source `kanicoro0/regular-polygon-dissection@757b4a18eea87584707afe09edc34cd3d36325cd`. Upstream uses Lean/mathlib 4.19.0; local verified geometric assets are on Lean 4.32.2. A cross-version replay is **not** an import in one Lean kernel. Upstream proof/code Apache-2.0 (preserve applicable notices; mark changes); paper/figures CC BY 4.0. Do not copy paper prose or figures here.
- Independent audit: check proof-shortening against both the target and the Lean interfaces; pay particular attention to the origin of any putative certificate. Keep general reductions and actual geometry distinct.

The cloud checkout has an existing Lean 4.32.2 toolchain plus mathlib/Schoenflies caches. Pinned geometric asset source in the initial local inspection: `tara-sooo/math@1861add9da902819bf2627365038e113ca14a251` in `research/dudeney-curved/formalization`. Two files in that **older checkout** already had local modifications when this work began. Do not write there or use unrecorded edits as a remote dependency. No package from this new branch was kernel-checked at the instant this initial handoff was saved.
