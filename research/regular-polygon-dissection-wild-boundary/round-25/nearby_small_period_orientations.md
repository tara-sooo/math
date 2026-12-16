# Four further small-period hexagon orientations excluded in every square phase

**Executed exact exclusion.** Use the same proper-nondiscrete normalization and the \((J,Y)\) orientation data of [Round 06](../ROUND-06.md). This run excludes all \(326\) entries with
\[
 (J,|Y|)\in\{(70,16),(72,12),(74,16),(70,20)\}
\]
and either relative sign of \(Y\), every allowed square distinguished-side index \(k\), all real centers, and all three independent real horizontal shifts. It extends [Round 24's full \((72,16)\) orientation exclusion](../round-24/complete_one_small_period_orientation.md); the four new squared-norm values \(5668,5616,6244,6100\) are different from \(5952\). The physical periods are \(d=3/\sqrt{J^2+3Y^2}\). This is not enumeration of the entire remaining norm range.

## Geometry and exact cover

In period units the hexagon vertices start at \((\sqrt3Y/3,J/3)\) and rotate by \(60^\circ\). For \(D=J^2+3Y^2\), the normalized common area is \(\sqrt3 D/6\), and the usual distinguished-side reduction gives a square side \((U,k)\) with \((U,k)>0\) coordinatewise, \(U^2=\sqrt3 D/6-k^2\), and \(12k^4<D^2\). Global horizontal reflection permits the chosen square side chart if both signs of \(Y\) are retained. The counts per sign are:

| \(J\) | \(|Y|\) | \(D\) | allowed \(k\) per sign |
|---:|---:|---:|---:|
| 70 | 16 | 5668 | 40 |
| 72 | 12 | 5616 | 40 |
| 74 | 16 | 6244 | 42 |
| 70 | 20 | 6100 | 41 |

The exact center-mask method is unchanged: two independent vertical shifts in a closed \([-60,60]^2\) outer box, and a covering triple of shift masks relaxed to all real shifts. The program verifies the bound on that outer box for **each** geometry by the sum of the two actual vertical support half-heights. It uses exact algebraic geometry for \(\mathbb Q(\sqrt3,U)\), outward slope/intercept intervals, signed integer floor/ceil at center-box corners, and closed endpoint sweeps. No orientations or offsets are sampled for exclusion. The sample points are edge subdivisions of the two actual normalized polygons, including the vertices.

The [executed ledger](nearby_cover_results.txt) records \(319\) exclusions with 60 samples. The seven incomplete cases were restarted from the full domain with 80 samples and all excluded (no 120-sample replay was needed). The final trees have \(64{,}308\) tested boxes, \(32{,}317\) rejected terminal boxes, and zero resolution-limited or queued boxes; \(64{,}308=2\cdot32{,}317-326\). Computation that stopped in an earlier replay did not count as an exclusion.

Run [the batch driver](cover_small_period_shapes.py) with no arguments for these four magnitude pairs, using Python 3 and C++17. It imports the exact field and compiles the checker from Round 24 in an isolated temporary directory. Other runs can pass a closed integer norm interval; only generic \((J,Y)\) satisfying the known orientation conditions are then included, and the code checks its enclosing center bound before any claim. A remaining box is explicitly reported as unresolved. This geometry-only screen is a necessary test; the currently excluded entries are not passed to the independent Hall or connectedness tests.
