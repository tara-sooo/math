# Restart checkpoint 03: curved four-piece lower bound

**Not a proof of CORE-J3.** The source target is
`RegularJordan.CORE_J3`, on the genuine positive equal-area regular hosts,
with independent reflected/nonreflected isometries, exact covers and disjoint
interiors of the real closed Jordan pieces. It is equivalent on this kernel
to denying an actual **three**-piece dissection for ascending side counts
(`RegularJordan/JordanReduction.lean`). No synchronized finite structure is
a hypothesis of that target. The previous compact-piece project is unchanged.
Only this dedicated branch may be written.

Source mathematics: [Round 02 at its fixed commit](https://github.com/tara-sooo/math/blob/7c81e7f8259201c8be2b99eb5747b91df483d434/research/regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md).
Pin and license data: see `vendor/regular-polygon-dissection/` and
`lake-manifest.json`. See `PROGRESS-02.md` for preceding checkpoints.
This entry records incremental checks through `5b4a46b` plus this batch.
Verification means this module exited successfully on Lean **4.32.2**;
the printed dependencies of the named results were at most
`propext, Classical.choice, Quot.sound`. It does not mean a fresh complete
build of the eventual main declaration.

## What now runs

1. The true physical graph of the placement, its actual Jordan faces and
   the common finite selection of straight carriers are available in
   `CurvedJ3/PhysicalSkeleton.lean`. The selection includes endpoint and
   through-germ invariance. `CurvedJ3/ExteriorReturn.lean` is the abstract
   measure-free first-return machinery. The concrete tagged point dynamics,
   whole interval extraction and restricting their true endpoints to a
   residual component are being integrated; do not infer those conclusions
   solely from the abstract return machinery.
2. `RegularJordan/{PhysicalEuler,IncidenceTree,GaugeWalk,ResidualDichotomy,PhysicalTrace,Wings}.lean`
   supply the handshakes, numbered rectangle multigraph, rank-one holonomy
   with actual endpoint lifts, and two-wing coverage. In particular
   `Incidence.finite_or_even_fibers` counts unsigned uses at each actual
   **owner and coordinate**, not just parities of formal owner labels. A
   rank-one component with infinite generator has at most one periodic
   basepoint; all nonzero boundary exponents compare there, with each
   conjugating path lifted from the correct actual boundary point.
   The dichotomy is uniform for all physical queries. Building the input
   graph and its boundary walks from the real bands is still required.
   `ClosedIncidence.real_component` identifies connected components of a
   finite closed carrier union with the actual reachable intersections,
   with no abstract connectedness certificate required.
3. Weak ANGLE now has a smaller entry point:
   `EndpointAngles.angle_at_ends`, `EndpointAngles.weak_from_cut_ends`.
   Use only the first and last **straight** collar directions of each
   rectangular owner's remaining slot. Starts and ends are independently
   reindexed by internal cut ends and cap gaps. Each internal end has
   opposite two-owner directions, hence contributes π. Each cap gap has
   genuine rim turn 2π/m if a tip, zero otherwise. The result uses
   internal cut count i; 2χ_H−R=G−p and R=i+G give i≡p mod 2.
   There is no need to pair every curved edge sector or define a tangent.
   `AngleInventory.matched_slots` handles reflected arcs. To supply the
   common positive orientation of an owner's straight collars, one can
   approximate that single owner while freezing the collars and exterior
   marker paths (no simultaneous polygonalization premise).
   `PolyCollarSides.same_side_on_retained_collar` is the local inside/outside
   transfer. See also `audit/SHORTENING-05.md`. This last complete
   single-owner positive orientation construction remains to be connected.
4. The global geometry-free weak negative classification remains exactly
   9+7+6 signatures for (3,4),(3,6),(4,6). The 4,6 terminal on the port
   data is proved. `GapTriangle.actual_triangle` and
   `GapTerminal.impossible_on_sheet` connect either triangular case's
   actual cap data (including lengths, endpoint pairs and a boundary walk)
   to the finite auditor's sheet test, without assuming an enumerated
   successful trace. `audit/Gap{Fast,Census,Exclude,Reading}.lean` supply
   canonical re-reading and the audit interfaces. The actual full 3,4 and
   3,6 computational sheet exclusions are **not claimed here**: the
   independent cap checker is being replayed in small kernel parts, not
   via a trusted external solver. The large one-shot kernel attempt was
   killed (exit 137); its JavaScript result is not a Lean proof.
   `UnitFrames.unit_side_squares` and `UnitFrames.hex_area_gt` handle true
   unit-radius coordinates and a strict hexagon area lower bound by two
   disjoint explicit rectangles. Remaining area transfer uses the upstream
   unit right triangle and square computations.
5. Single-tag edges and owner circles have a checked new geometric
   assembly. `PolyOwnerCycle.redraw_actual_jordan_cycle` constructs the
   new Jordan curve from the original one. `PolySoftMatch` and
   `PolyMarkedComponents` avoid demanding matching subdivisions inside
   the frozen straight skeleton; only the remaining live curved edge
   classes need be individually matched. `PolyWeakOutput` targets the
   exact cover/preconnected/finite-segment statement of the external
   polygonal result, not the original curved pieces.
6. External E at fixed 757b4a18 (Lean 4.19 originally): 33 out of 374
   original source files currently accepted on the same 4.32.2 kernel in
   the first published batch (ProblemStatement, OrbitSign, Chunk000).
   See the source map and accepted-replay metadata. The second 35-file
   chunk is not counted here until it passes. Upstream warnings on ported
   code may be accepted, but `-E hasSorry` is explicit there; new project
   files retain all-warning-as-error. E may be invoked only after proving
   actual exact finite-segment, preconnected-interior replacements.

## Resume in order

- Finish genuine first-return interval closures, separation and local
  singular-cut injections, then trim strictly inside each actual return
  domain and transport each chosen middle through the full interval word.
  Number residual slots per owner. Horizontal graphs may be subdivided
  *independently* across tags. Compute the actual classes of rectangles,
  circuits and cap gaps. Every rectangle side belongs to one cap-reaching
  return; an uncut cylinder can be attached but cannot be the sole part
  of a component, since its owner meets another owner at a genuine site.
- Extract the weak ledger and true marked cyclic rim words, orientations
  and lengths. Keep the local singular injections **inside the same**
  component. For χ=1, prove the real boundary is one circuit using the
  ribbon tree (a closed boundary orbit hits each cut of a tree evenly).
- In the χ≥0 branch turn finite residual reachability into saturated marks
  off the selected straight set, complete guarded compatible redrawing,
  and feed weak replacement outputs to ported E. In the zero-mod-two
  alternative show all residual slots covered by the ends' true wings
  (there is no uncut cylinder in the infinite-holonomy branch).
- Finish and replay the small audit certificates and the complete polygonal
  import **independently** of the preceding geometric work. Build the
  unconditional final theorem, check all its imports, report
  `#print axioms` from the actual final exported theorem. The user did not
  ask for CORE-LOW or CORE-FILL and neither is a dependency.
