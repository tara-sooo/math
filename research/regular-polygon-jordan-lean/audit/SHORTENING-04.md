# Independent audit 04: canonical cap certificates and whole-owner deletion

Scope: the Jordan all-pairs four-piece target. The unrestricted compact-piece work remains frozen.

## Finite negative-Euler sheets

Each refined cap can start at any true polygon tip and can be read in either direction. Minimize an integer score over its true-tip dihedral readings (the executable score is the base-eight value of the symbol word). This does not relabel any complementary component or identify two pieces. In reverse readings the outgoing interval is the old incoming interval, not the old outgoing one. Both physical flags of each reindexed interval must follow it. The general witness `choose_reading` is proved in Lean.

For an interval between consecutive cap symbols, retain the unordered pair of endpoint colors. Add the private bit for a **source interval with both endpoints true tips**. Exactly these intervals are uncut complete triangle sides, since the symbols are all refined gaps and the initial numbering is at a true tip. A complete triangle side is strictly longer than any target interval and than every proper interval of any triangle side. Therefore its actual mate is also an uncut triangle side; this argument does not constrain walks with equal endpoint colors arbitrarily. The ordered cyclic plane drawing and each piece isometry stay unchanged. The XOR of masks of these enhanced keys must be the same on the two caps, by equality of keys on actual pairs. This cuts almost all of the formal Cartesian product **before** reconstructing candidate matchings.

Independently executable census (after the port and uncut-side count tests; labels are never permuted):

| caps | raw ordered word pairs | dihedral + equal signatures | key-compatible unoriented perfect matchings | after disk connectivity and full-side metric |
|---|---:|---:|---:|---:|
| triangle / square | 58,644 | 107 | 371 | 0 |
| triangle / hexagon | 54,000 | 32 | 74 | 0 |

3,4 matching leaves by shape in the existing table order: 212, 75, 0, 27, 27, 15, 15, 0, 0.
3,6 leaves: 0, 56, 0, 0, 6, 6, 6. `node audit/gap-canonical.js` reproduces both tables. This replay is an independent calculation, **not** itself a Lean proof or the main theorem. `GapFast.lean`, `GapCensus.lean`, and `GapExclude.lean` provide the general soundness of taking representatives, comparing signatures, subdividing each cap census by prefix, and transferring its result back to an actual boundary matcher. They passed Lean 4.32.2 with warning-as-error and standard axioms only. Numeric rows and the all-pairs Jordan extraction are separate obligations; do not infer their completion from these modules or from one checked numerical tile.

## Rank-one and zero-GAP audit refinement

For any nonnegative complementary cell P, the bipartite graph of components of its two horizontal residual graphs, with one edge per residual rectangle or whole cylinder, has circuit rank at most 1−χ(P). If there is a whole cylinder, at least two distinct owners previously met the rim in a true open interval so there is at most one whole cylinder. Its true owner circle embeds on **both** horizontal levels, each cycle rank is at least one, and the resulting bipartite circuit rank is at most −χ(P). Thus this case already belongs to the tree/finite orbit branch. No whole cylinder is left in the infinite rank-one case.

When there is no whole cylinder, zero of the *sum over all boundary circuits in the actual endpoint graph with owner and coordinate* implies every residual rectangle is covered by its recorded wings, without a separate open-and-closed propagation argument. Each rectangle's two vertical sides contribute its two true endpoints exactly once to the sum. Each such occurrence is a point of this particular owner circle; distinct owners at the same coordinate give different edges. In a circle with a finite nonempty family of middle subarcs removed, every true record endpoint outside their open interiors belongs to one unique intervening residual slot. The two positive-length records that end there, if two do, are consecutive in the cyclic order, and their wings lie in this same slot. There are therefore no cancellations against a distinct rectangle. Both endpoints of this rectangle agree, so the two wings meet and exhaust the full interval. This includes a lone record on a circle closing at its own common true endpoint. All owner slots are rectangles here, so there is no unrecorded seed.

This is a statement about the **sum** of actual endpoint edges. It does not by itself prove one boundary circuit for χ=1. One may use a ribbon-tree argument there. If a facewise subdivision with connected interior-edge dual is already available, an alternative is the mod-two bound b≤2−χ: all F face boundaries and any b−1 boundary circuits are linearly independent in the 1-skeleton cycle space. Interior-edge coefficients force all face coefficients equal; a boundary edge in the omitted circuit forces this value to zero, then each remaining disjoint boundary circuit coefficient is zero. Compare F+b−1 with E−V+1. No orientability or surface classification enters this argument.
