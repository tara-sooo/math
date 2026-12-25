# Verified progress and exact remainder (25 Dec 2026)
Goal: CORE-J3 only, with the original unrestricted individual planar isometries
and the original genuine closed Jordan pieces on both placements. This is
not a proof for arbitrary compact pieces, and is **not yet a complete proof of CORE-J3**.
The last checked code baseline referenced here is 2b725b5, plus this batch.

## Kernel-checked, individually (Lean 4.32.2)
- One actual Jordan piece can be split into two with disjoint interiors and
  exact closed union, by the ambient Schoenflies equivalence with two closed
  half-disks; see RegularJordan/Refinement. No hypothesis about its area.
- For three actual pieces of a convex host, original physical rim/interior
  resources sum to four on each level. The boundary graph on each genuine
  owner curve decomposes into finitely many proper compact arcs with constant
  neighbour away from its endpoints (CurvedJ3/Physical, PhysicalEdges).
- Local directed-angle identities modulo a full turn do not require tangents of
  a curved internal germ (RegularJordan/ModuloAngles). The modulo-angle input,
  once summed over a true complementary component, gives precisely the weak
  deficit integer and parity required by CurvedJ3/WeakLedger.
- CurvedJ3/WeakClassification: the all-m,n global search from the weak Euler
  ledger is kernel-checked, not an external oracle. A negative cell occurs
  only for three pieces, with (m,n)=(3,4), (3,6), (4,6), respectively
  9, 7, 6 signatures. There is one negative cell with Euler value -1 and
  all others have value +1. CurvedJ3/RimAssembly closes the 4,6 branch for
  actual **tagged rim data**, assuming the stated geometric extraction of
  those data, not merely assuming a successful quota test. The analogous
  closed-from-data result for triangle cases is not (yet) asserted here.
- CurvedJ3/PairedCaps, CapCover and PortFromRims derive the port tests from
  matching, connectivity and separated caps. RegularJordan/SideLengths
  telescopes real lengths in each straight rim partition, transports them
  through the paired intervals and gives the single full side versus one or
  two whole sides obstruction; no number field is needed in the curved branch.
  audit/GapChecker, GapWords, GapTrace and GapBridge are kernel-checked finite
  search machinery and completeness lemmas; the prototype's executable output
  or a JavaScript check is not a kernel proof of all final finite tables.
- RegularJordan/{PolyTrim,PolyFamily,PolyAssembly,PolyGraphGlue,PolyLinear,
  PolyCoverage} supply actual trimming, finite families of embedded polygonal
  substitute edges and an actual homeomorphism of the unions of the old
  and redrawn graphs. The coverage machinery is conditional on the
  separation/containment, face and incidence inputs that it lists. It
  does not yet construct a simultaneous exact redraw from arbitrary pieces.
- The imported outside polygonal-only theorem still needs its 4.19 → 4.32.2
  port on the **same** kernel. The checked coordinate conversion and first
  ported modules do not imply it; see vendor/regular-polygon-dissection.
  No frozen source branch was modified.

## More direct route for §4 (independently checked on paper, not all in Lean)
In each component P use a bipartite multigraph G with one vertex per connected
component of the two residual horizontal graphs and one distinguished edge per
residual **rectangle** or entire uncut cylinder. Moving horizontally has
identity owner action; the evaluation of every relevant actual path factors
through a path in G. Write a_S,a_T for the numbers of horizontal components,
l_S,l_T for their total graph cycle ranks, R for the number of rectangles and
U for the number of intact cylinders. Then
b(G)=R+U-a_S-a_T+1=1-chi(P)+U-l_S-l_T.
For k=3 at least two different owners have a nondegenerate outer interval:
otherwise the closure of a single owner's boundary contains the whole rim.
Inclusion of two plane Jordan circles forces equality, so its Jordan piece
would be the whole host; another piece has nonempty interior, contradiction.
All positive rim intervals have finite return records, hence U<=1. If U=1
the whole original owner circle lies in the residual graph on *each* level,
so l_S,l_T>=1. In all cases b(G)<=1-chi(P). This requires true graph ranks
and a genuine extraction, not fictitious inequalities in a witness structure.

A boundary side of a removed middle strip has a unique neighbouring residual
rectangle; as it slides through its record wing to the actual endpoint, it
uses that very same **numbered** rectangle because no other middle strip
intervenes. Hence in the sum of all boundary circuits every rectangle edge
of G occurs twice and an intact cylinder edge occurs zero times. This is not
merely the parity of occurrences of owner *labels*.

Select a tree in G. After root framing, every tree transition is identity.
If chi>=0 at most one other edge remains, giving generator h. The exponent
of that edge in each boundary walk has even total (signed and unsigned
counts agree mod 2). The finite-order case gives finite actual coordinate
orbits in every horizontal slot. In the infinite-order case a Euclidean
plane isometry has at most one periodic point, fixed by h. Compare at a
common frame by lifting the connector backwards from each *actual* boundary
start. Its two traversals cancel as actual edges; signed counts of a chosen
concrete edge reduce to the exponent times its count in the unique identical
closed lift of the generator (or zero for exponent zero). See
audit/HOLONOMY-RANK-ONE.md. Vanishing actual endpoint parity implies every
incident recorded endpoint has both wings, and openness and closedness in
the finite occupied ribbon component imply complete wing coverage there.
The one-circuit version also yields that chi=1 cells have exactly one
boundary circuit (each is individually null in the tree). Thus no surface
classification, determinant/orientation character of the core, or explicit
annulus / Möbius boundary word is needed. These are proof plans until the
graph, finiteness, wing propagation and lifted paths are actually integrated.

## Continue
1. Complete actual (maximal) return-window extraction with both exceptions
   and total pairing from arbitrary 3-piece witnesses.
2. Build a finite counted object by those windows, numbered rectangles and
   level graphs, prove both incidence and Euler formulas and weak ANGLE,
   local injection for tip-free cells, genuine cut positions and colours.
3. Finish the graph-based finite residual-orbit/coverage alternative and
   use the simultaneous redraw and the same-kernel external obstruction.
4. Complete both triangle residual searches and their exact length
   exclusions from the true regular hosts and equal positive areas.
5. Compile the canonical geometric statement and every unconditional bridge,
   run the full package reproducibly, and check the final printed axioms.
Importable individual modules and mathematical design are partial results,
not a substitute for that final check. Never use sorry, custom axioms or a
native-code evaluation as an unchecked proof.
