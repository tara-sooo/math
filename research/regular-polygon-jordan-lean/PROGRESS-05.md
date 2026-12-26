# Curved CORE-J3: resume from cdf333d (2026-12-26)

The full lower bound for general Jordan pieces is **not yet proved**.
The statement is unchanged: independent rigid motions, including reflections,
exact closed covers and disjoint interiors, with no boundary-measure or
smoothness restriction. Earlier compact-piece work has not been changed.

## What the intervening branch actually added

* On the fixed parent `cdf333d052650badca08195380e003a1f2313933`,
  `RegularJordan/ActualIncidence.lean` constructs physical, componentwise
  results from regular-host dissections into three pieces. In
  `ActualSlots.regular_counts`, exceptional cuts inject toward the actual
  interior triple sites of the same component. On both levels the ends of
  each of the *same numbered* residual rectangles are counted: two per
  internal location and one per rim location. Neither a cap gap bijection
  nor the full horizontal Euler and weak angle ledgers is assumed proved
  by these statements.
* The saved upstream port manifest accepts **118/374 original modules**
  across the base pair and chunks 000–003. Its accepted axiom log now
  includes `CornerOrientation.raw_face_side`. This does **not** include the
  terminal polygonal obstruction. Old PROGRESS-04's prefix is superseded.
* The historical physical job [51903186052](https://github.com/tara-sooo/math/actions/runs/51903186052)
  built the canonical physical modules. Its default target failed on new
  lint-as-error diagnostics in GapGeometry, GapMachine and CyclicPorts;
  the final audit step was skipped. On our shared cloud we corrected the
  individual proofs, preserving every statement and the strict linter.
  All three named modules plus their local prerequisites now pass Lean
  4.32.2 with `-E hasSorry -DwarningAsError=true`. A whole default-target
  pass is **not** inferred from these three successes.

## Next integration points

Direct work: genuine cap gaps and true polygon vertices; physical horizontal
degree/Euler counts in each residual component; orientation and simultaneous
guarded redraw of the residual Jordan seams; full migration of the upstream E
terminal. The independent finite check prioritizes the two (3,6) allocations
left after the source-length and port tests. (3,4) certificates and the
connection of negative and nonnegative branches to the unrestricted theorem
are not yet complete. See `PROGRESS-04.md` for the earlier foundations and
`vendor/regular-polygon-dissection/resume/` for upstream source reconstruction.

## New checked extensions after the resume

* `RegularJordan/HostCorners.lean`: in the actual Euclidean plane, the
  extreme points of the explicit regular host are **exactly** its prescribed
  vertices; at nonzero radius these labels are pairwise distinct. The proof
  uses strict convexity of the circumdisk. It rules out a straight-through
  segment at a prescribed corner without a piece-frontier assumption.
* `RegularJordan/ActualHorizontalGrid.lean`: a closed arc with retained
  endpoints, or an embedded Jordan circle with two retained points, in the
  actual mesh can be recovered as a union of those same numbered edges.
  This is the mesh lemma, not yet the local Euler formula for every
  component. `recovers`, `tiles_arc`, and `tiles_circle`, as well as the
  two exported HostCorners results, have Lean 4.32.2 strict-mode checks
  with only `propext`, `Classical.choice`, and `Quot.sound`.
* The recovered polygonalization integration sources are safely isolated
  under `wip/polyreplace/`; appearance there never asserts a passing build.
* `audit/HexDecision.lean` / `audit/Sheets36/`: all seven negative
  triangle–hexagon ledger signatures now have a complete finite
  rejection given the physical port/length/word inputs listed in
  `AuditHexTerminal.negative36`. In particular the two residual
  allocations (one and four canonical word pairs respectively) have
  kernel certificates, not just zero counts from JavaScript. Deriving
  these inputs unconditionally from the original Jordan partition is
  a separate task.
* Polygonal E port: the earlier 118-input prefix was replayed from empty
  local outputs on this cloud. Newly accepted Chunk004 adds 23 original
  sources, with standard-axiom checks of `real_eq_exterior` and
  `correction_at_flat`. The port now stands at **141/374**, five of 13 chunks.
* `RegularJordan.PolyPhysicalRows` was reverified and moved from isolated
  work-in-progress to a canonical module. With an actual three-piece
  arrangement and its actual two cuts, any two retained physical arc
  carriers either coincide or meet only at common marked endpoints.
