# Independent audit 07: all seven triangle–hexagon negative shapes

The package is still a partial formalization of the curved lower bound.
This checkpoint does not introduce any condition about smoothness, polygonal
piece boundaries or zero area of the original boundary. It is also not a
proof that every Jordan dissection already provides all terminal inputs.

## The numerical certificate

Starting from the seven `AuditPort.table36` shapes, the existing
`AuditHexFive.two_shapes` checks that every allowed allocation other than
source size four is one of just two. Each of these is now excluded by the
standard Lean kernel, not by trusting a JS result:

| Shape/allocation index (zero-based) | Starts at a true tip: raw source × target words | Compatible canonical pairs | Checked declaration |
|---|---:|---:|---|
| 1/3 | 36 × 360 | 1 | `CurvedJ3.AuditSheets36.exclude1_3` |
| 1/5 | 90 × 60 | 4 | `CurvedJ3.AuditSheets36.exclude1_5` |

Actual words need only be dihedral readings of finite true cap sites.
Every permitted prefix and its residual multiset is checked by ordinary
`decide +kernel`; an exact finite-list certificate, parity signature and
the small-band checker reject the five compatible pairs. The JS generator
merely proposes lists and source; it is not an oracle or dependency of the
mathematical implication. `audit.HexDecision` joins these two certificates
and the source-size split. `negative36` printed only `propext`,
`Classical.choice`, `Quot.sound` on Lean 4.32.2, December 26 05:51:27 UTC.

## Replace the four-source premise by three measured actual sides

`audit.HexPhysical` is a different, stronger endpoint. Its input consists of:

* an actual ordered allocation in one of the seven shapes, actual cyclic cap
  readings, actual interval-pairs covering every occurrence exactly once,
  recorded counts and their port test;
* three nonempty consecutive source rows of total length A **each**, matching
  lengths on the two ends of every band, each target interval of length at
  most B, and A>2B with zero ≤ B;
* the disk walks, unordered endpoint colors and the usual row-length data.

There is no separately assumed search trace, matching signature, pass of the
last finite checker, or bound on the number of crossings in the four-source
case. A triangle side of at most two intervals cannot consist only of
intervals of length ≤ B. With four intervals total and three nonempty sides,
at most one crossing is possible; the physical port classification needs two.
The other sizes use the two concrete sheets above.
`CurvedJ3.AuditHexTerminal.actual_hex_negative` was checked with Lean 4.32.2,
`-E hasSorry -DwarningAsError=true`, exit 0, at 06:01:37 UTC. Its axiom list
is exactly the three standard axioms. For arbitrary equal-area regular hosts
the separate endpoint `RegularJordan.UnitFrames.from_actual_36` has the
right side inequality; the measured A,B must still be identified with those
sides when the actual gap extraction is assembled. `DiskWalks` and
`Lengths` describe geometric input, not automatic properties of arbitrary
lists or of `Excludes`.

## Preserve *physical* labels before asking for a canonical cap word

It is incorrect to permute just the printed signature or occupancy while
keeping the two endpoint words in an old color numbering. In particular,
duplicate signatures need not describe the same complement component.
`audit.NamedCaps.choose_named_rows` lifts a row permutation to a permutation
of the actual component identifiers (without injectivity of the row
projection). For each identifier list the alphabet is the actual pairs
`(component,flat),(component,tip)`; the code is exactly
`2*idxOf(component)+tip.toNat`. `accounts_actual_sites` checks all quota
entries, including indices outside the alphabet, and the word length.

`audit.NamedReading.choose_both_named_caps` makes this choice **once** for
both caps and recovers the original-shape flat allocation plus both
`capWords` memberships and both canonical tests from the actual r,v,w
site counts. Each output includes membership in the genuine dihedral
readings of its own raw word, not merely multiset equality. The starting
symbols in this interface are true tips, which can be chosen as the
initial points of the nonempty polygon rims. Both named modules were
checked independently on Lean 4.32.2 with Werror and standard axioms only.
The physical matching must likewise be read with the same two chosen
dihedral numberings; the outgoing interval becomes the old **incoming**
interval after reversal (`AuditGap.oldEndpoints`).

## Reproduction and scope

With the project's pinned toolchain and dependencies, build
`+audit.HexDecision`, `+audit.HexPhysical`, `+audit.NamedReading` as Lean
modules; their source files already contain the axiom queries. The raw
branch checkpoint cdf333d052650badca08195380e003a1f2313933 alone did not
contain these triangle–hexagon completion files. In rebuilding their
previously existing general prerequisites, seven current modules needed
only strict-style cleanups (unused simp arguments/tactics, a private
argument name, or the new spelling of a tactic). No lint option or
geometric assumption was weakened.

The square–hexagon result, this triangle–hexagon finite terminal, and the
triangle–square finite terminal are **different** branches. The need to
derive global ledger counts and real incidence, and to treat nonnegative
Euler components and the polygonal endpoint, cannot be discharged by the
finite exclusions above. The related externally supplied papers on
rectangle/monotile dissections and a separate partial formalization impose
different hypotheses and are not imported here.
