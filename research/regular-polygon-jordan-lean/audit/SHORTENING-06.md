# Independent audit 06: replace costly cap censuses by true-side identities

All the statements below concern actual *numbered* source rows, cross intervals
and mate endpoint colors. A JavaScript census and a conditional arithmetic
lemma are neither an all-pairs theorem nor a proof that this data has
already been assembled from the geometry of every Jordan dissection.

## Four triangle intervals and one special target flat

Assume three nonempty source rows totaling four intervals, two cross intervals,
common color T at all three source tips, and exactly one occurrence of T on the
target, at a flat. The three rows have lengths 2,1,1 in some order. The singleton
rows are longer than every target interval, so the two crossing intervals fill
the same complete source side. Both touch one of its true tips; hence their
distinct true target mates both touch the unique target occurrence of T. At a
flat the preceding and following outgoing intervals lie on the same true row.
Their combined length is therefore at most one complete target side, whereas
their source lengths add to the strictly larger source side: a contradiction.

* `audit/FlatIncidence.lean`: a unique flat identifies the row of any incident
  interval, using a left inverse for the cyclic successor. No axioms, not even choice.
* `audit/FlatMass.lean` and `MarkedFlatBound.lean`: two different intervals in a
  target row have sum at most its mass, even without Nodup of all target rows.
* `audit/SplitSource.lean`: counts actual source ends of crossing pairs, and proves
  `two_cross_fill_one_side` from four intervals, two crossings and no crossings
  on a singleton row.
* `audit/FourFlat.lean`: `four_source_unique_target_flat` composes these with
  true color transport (unordered), injectivity of real cross mates, row sums
  and strict length inequality. Kernel 4.32.2, warnings as errors, exit 0,
  axioms exactly `propext`, `Quot.sound`.

The precomputed (3,4) negative ledgers numbered 0,3,4 with occupancies 2,4 have
precisely this data once each cap's gap labels are read. In the JS census these
six raw occupancies represent 58/107 canonical compatible cap pairs (and 16,560
allowed pre-canonical cap-word pairs); applying this *before* cap renumbering
removes two largest target-word censuses. A Lean bridge from the table allocations
to the actual color and original true-side reading is distinct from FourFlat.

## Three crossings, one target flat

When all target intervals except u,v are full target sides of length M and
u,v together form one target side, strict length implies any same-target mate
of u or v must be the other one: it cannot be itself or a full target side.
Consequently u and v either both cross or neither crosses. Among three distinct
crossing target mates the total length is therefore 2M or 3M. This does not
depend on the number of other full sides, directions or coefficients of a
general row graph.

* `audit/OneSplitTarget.lean`: `proper_parts_share_cross`,
  `three_cross_one_flat` kernel 4.32.2; warnings as errors; exit 0; standard
  axioms `propext`, `Classical.choice`, `Quot.sound`. Only an ordered value
  type for comparing the lengths and a commutative monoid for their sums are
  required; no real area or Jordan boundary measure is used in this lemma.

On a triangle with five source intervals there are two flat cuts. Unsplit
long source sides pair amongst themselves, hence their number is even. It
follows that both cuts fall on just one source side; if three or more intervals
cross they are exactly its three intervals. The target lemma then excludes the
(3,6) middle allocation and the (3,4) occupancies 1/3,3/6,4/6 as soon as the
strict scale exclusions are inserted (source side unequal to 2M,3M).
The complementary (3,6) source-four case already uses only A>2M, checked in
`HexThreshold.lean`. The last (3,6) occupancy is different: it has three source
flats, no target flat, and needs a disk-walk connectivity or a certified cap
pairing test.

For the alternate common numerical route use the per-sheet standard-kernel
tests, not the JS result or an unfinished aggregate. Substituting necessary
geometric conditions for a complete argument is not permitted.

## Source count and complete residual allocation list

`audit/SourceFive.lean` checks the actual source row-length classifications: with five original intervals and at least three crossings the three crossings exhaust one row; with six intervals only the patterns 2,2,2 and permutations of 4,1,1 survive even unsplit parity. Both declarations are kernel-checked with the standard three axioms. `audit/HexFiveShapes.lean` checks without native evaluation that all seven triangle--hexagon shape tables subject to the physical port tests and source not of size four reduce to exactly two specified occupancies of table 1. This finite implication passed Lean 4.32.2 in 2.65s on the shared executor with only `propext`, `Quot.sound`. It does not itself rule out the second occupancy.
