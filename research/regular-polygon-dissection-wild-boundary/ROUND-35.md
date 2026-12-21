# Round 35 — triangle exclusion, finite boundary matching and bad motion at triple contact

**Research status, 21 December 2026.** The general four-component lower bound remains open here. This round proves the bound for **an equilateral triangle versus every equal-area regular polygon with at least 20 sides**, and supplies general necessary conditions on hypothetical three-component dissections. No counterexample is claimed. The proofs are classical arguments, with an integer computation in the triangle theorem. They have not been formalized in Lean.

Start from [Round 34](ROUND-34.md) at [b61d5d0](https://github.com/tara-sooo/math/commit/b61d5d0d2ed157f3049584a437637455c84d298f). The dedicated branch is [research/regular-polygon-dissection-wild-native-round-35](https://github.com/tara-sooo/math/tree/research/regular-polygon-dissection-wild-native-round-35).

## Exact problem and conventions

The hosts are distinct equal-area closed regular polygons. A finite family of compact sets covers the first host, and their images by individual Euclidean isometries cover the second. In each placement their ambient interiors are pairwise disjoint. We count the sum of the numbers of connected components of the interiors. No boundary nullity, connectedness, local connectedness or orientation restriction is implicit. The [initial reduction](ROUND-01.md) and [wild-locus argument](ROUND-02.md) reduce a counterexample to three regular closed cores $A_i$ with connected open interiors and connected exteriors, all three non-Jordan. See also [the audited Jordan theorem](../regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md) and [the proper nondiscrete exclusion](round-28/complete_proper_nondiscrete.md).

Write $F_i=\partial A_i$, $B_i$ for the closure of the non-locally-connected locus of the core, $K=\bigcap A_i$, and $Z=\bigcap B_i$. Sites are tagged by their placement. The **full** graph has edge $i$ exactly on $A_i$ and the **bad-only** graph exactly on $B_i$, with edges given by the real motion of the label. A component in either graph counts reachable tagged positions. A frame remembers the whole composed isometry and the tag. A finite component can still have infinitely many frames if the group of actual returns fixing a site is infinite. None of these is just the unrestricted group orbit.

## Results

| What is established | Proof and scope |
|---|---|
| Four interior components are necessary for $3$ versus $m\ge20$. | [Triangle and a neighborhood of the disk](round-35/triangle_twenty.md). Even the geometric tests necessary for fractional transport cannot hold. Round 34 gave $m\ge200$. The new threshold is sufficient, with no minimality claim. |
| A whole open interval of exclusive rim cannot wander indefinitely before reaching an actual rim or full triple. | [Intrinsic layer return](round-35/layer_return.md). Finitely many open pieces and exceptional parameters suffice without any hypothesis on bad components. Every nondegenerate layer either belongs to a finite terminal chain or is periodic. |
| Finite $Z$ in both tags forces **all** bad-only physical components finite. | [Finite triple cycles](round-35/finite_triple_cycles.md). In particular the bad-only saturation of $Z$ is finite. The argument uses failure of connectedness im kleinen, slit separation, and the preceding return theorem. |
| If $Z$ has no straight segment in either tag, two copies of the rims have a finite signed isometric pairing by actual words. | [Directional germ matching](round-35/straight_germ_matching.md) strengthens the [finite-$Z$ matching and arithmetic consequences](round-35/finite_boundary_matching.md). It cuts at finitely many physical rays rather than assuming a bound on the intersections of point orbits with a line. |
| The same pairing holds for arbitrary $Z$ if each bad-only development has finitely many frames. | [Finite bad frames](round-35/finite_bad_frames.md). Enlarge the bad guards within each frontier and sum in a finite set of charts. This permits simultaneous triple badness on either or both banks. |
| At free direct angles a straight segment in $Z$ consists entirely of infinite full sites, for every unequal pair and every host pose. | [Localized affine defect and line arithmetic](round-35/all_infinite_free_angles.md). A sufficient condition valid also with reflections is a nonzero localized signed profile on a line with finite stabilizer. |
| Under that line condition either a whole triple-bad segment has infinite **bad-only** components or a whole triple-bad segment of infinite **full** sites is shared on both banks. | [Two-bank alternative](round-35/infinite_bad_or_two_shared_banks.md). The second case retains the finite bad islands of Round 34 when the first fails. |
| Every nonzero signed affine rim defect requires accumulation in $Z$ at infinite bad frame development. | [Componentwise localization](round-35/localized_bad_accumulation.md). The relevant infinite full components carry the entire defect. A limit point is not asserted to be an actual image of the original root. |

Here “free direct angles” uses the explicit torsion-free and linear-disjointness hypotheses in the linked theorem, not an assumption that an arbitrary solution can be perturbed. The finite boundary pairings recover the signed affine and endpoint obstructions of Round 34. In particular a straight segment in $Z$ is necessary for direct motions without a half-turn when one host is odd, and for the motion and count ranges of the negative-embedding test in [the endpoint paper](round-34/endpoint_flag_moment_and_infinite_corners.md). A pairing of boundary intervals alone supplies no Jordan filling theorem.

## Reproducible triangle calculation

From the directory containing [the Python certificate](round-35/check_triangle_twenty.py), run the following with Python 3 and NumPy and, for the second enumeration, Node.js.

~~~sh
python3 check_triangle_twenty.py
node replay_triangle_twenty.js
~~~

The Python program checks the analytic constants over rationals and gives [these counts](round-35/check_triangle_twenty.txt). The [second enumeration](round-35/replay_triangle_twenty.js) uses BigInt initialization and 32-bit masks. In a V8 run with separate calls for the four sign classes, all 18 count vectors agreed, for 908,201 tests including intermediate refinements. No boxes survive in any sign class. Both implementations use the same mathematical bounds and probe grid. The second run checks the enumeration and cannot independently certify those bounds.

## Remaining question

There is no proof that infinite bad-only developments are impossible, no general way here to remove double sharing on the same straight interval, and no general contradiction from signed boundary matching in all angular regimes. The triangle result does not settle $3$ versus $4$ or $3$ versus $6$. The [continuation note](round-35/RESUME.md) identifies precise remaining alternatives and records the proof commits.
