# Six old regions to five new pieces with specified motions

**The nine-piece question remains open.** Among 180320 tuples described below, 11 remain undecided. All have the same letter pattern. Keep A, D, E, G in place. Recut the union of B, C, F, H, I, J into five pieces with motions from B, C, F, I, J. Piece H contributes area on both sides but its old motion is omitted. The letters refer to the [ten-cell PT examples](../recut/README.md). Their shapes depend on the layout.

![Original ten cells of layout 7101, with the six-cell region highlighted](residual.svg)

The illustration shows layout 7101 before recutting. The green outline encloses the domain to be repartitioned. The dashed boundaries can disappear completely.

## What the search allows

Start with one of 28 layouts, namely seven phases and four placements as in the [three-to-two test](../recut/README.md). Choose $n$ labels, leave the other $10-n$ cells fixed and select one of the $n$ motions to drop. For every other label in the group, choose **any** isometry from its original source cell onto its original target cell, including the possible symmetries. A replacement piece can have any polygonal Jordan boundary and need not contain the old cell that supplied its motion. Each selected motion gets one replacement piece. The two residual regions are the unions of the $n$ chosen cells in the two parents.

| Recut | Tuples | After first area and component tests | After further tests |
| --- | ---: | ---: | ---: |
| Five to four | 143472 | 0 | 0 |
| Six to five | 180320 | 65 | 11 |

In the five-to-four row, ball comparisons eliminate 143469 tuples. The last three fail when the source components are assigned. This result also rules out the analogous tests with fewer changed labels by putting back fixed pieces. The [three-to-two result](../recut/README.md) separately allows the two motions to be entirely new.

The choice of fixed pieces and the restriction to old motions are substantial. For example, an exploratory first pass with all ten cells available, using 60 sample indices and at most 128 balls per comparison, left 2461 of 2912 tuples unresolved. The 11 here describe only the six-to-five row.

## Data and reproduction

* [pending.txt](pending.txt) contains the remaining tuples. The four fields are the layout, the bit mask of chosen labels, the zero-based omitted index, and ten indices into the pose lists in [poses.py](poses.py). Unused entries are zero. The four layout digits encode row, index within CASES, dodecagon reflection and pentagon cap reflection.
* [pending.json](pending.json) gives the two boundary loops and five rigid motions for every pending tuple, using rounded Cartesian coordinates. A point is a column vector. The map is the matrix product plus the offset. Exact reconstruction uses [export.py](export.py) with the tower field in the parent project.
* Run `sh verify.sh` using Python 3.10+ and g++ with signed 128-bit integer support. It checks both rows, compares the final list with the saved one, and takes several minutes. Run `python3 export.py` to regenerate the JSON and SVG. All decisions for the exclusions below have integer or algebraic checks. The floating-point search for test centers can change which witnesses are found. The script detects a changed final list.

## 1. Small disks as area witnesses

Write $U,V$ for the residual regions. A set of $m$ disjoint open disks of radius $r$ inside $U$ must send area $m\pi r^2$ to $V$. Suppose that the images of those disks under all permitted motions, restricted to $V$, lie in $m-1$ disks of radius at most $(1+1/(4m))r$. This is impossible since
$$
(m-1)(1+1/(4m))^2 < m.
$$
For $m=1$ this is simply a missing open set. Either assembly may serve as the source. This argument does not require connectivity.

[areas.h](areas.h) starts with a point of the omitted cell. It follows possible images to another old tile and pulls those points back under that tile's original motion. A finite closure suggests centers of $m$ source disks and $m-1$ target disks. This selection procedure is heuristic. The independent integer check in the function prove decides whether the disks give the stated inequality. In the five-to-four row some certificates use as many as 206 source disks.

[pack.py](pack.py) uses outward algebraic bounds to encode all half-plane and isometry coefficients within one unit at scale $10^{15}$. The grid centers chosen by the numerical search are regarded as exact rational points. Their two coordinates have absolute value at most 4. Each applied motion at such a center has scaled coordinate error at most 10, including division. The half-plane calculation uses scaled slack 150 in addition to the disk radius times the upper 1-norm of the normal. This covers the maximum coordinate and coefficient errors with encoded normal coordinates at most 5 and mapped coordinates at most 10. To confirm coverage by a slightly enlarged target disk, the maximum coordinate distance plus 10 must be at most $r/(8m)$ in scaled units. The Euclidean center error is then below $r/(4m)$. Products use signed 128-bit integers.

The three extra five-to-four exclusions concern B, C, H, I, J in layouts 6000 and 6001. On the pentagon side the two connected interior components consist of B, C and H, I, J. Each of the four connected pieces must belong to one of those components. [disks.cpp](disks.cpp) tries all 16 assignments. For each assignment some small disk on one side has no permitted destination.

## 2. Connected domains and forced assignments

For a chosen motion $g_i$, its admissible domain in the target is $g_i(U)\cap V$. [domains.py](domains.py) intersects each pair of convex cells exactly, keeps positive-area regions and connects them only along segments of positive length. The interior of a Jordan piece is connected. Therefore every positive-area fragment of that piece must belong to the same component of the domain. Allowing boundary contact elsewhere does not affect area.

[connected.cpp](connected.cpp) tries choices of one such component per motion. Test disks imply necessary alternatives among these choices. For instance, if a whole disk is inside source tile $j$ and the image under $g_i$ strictly avoids every target tile paired with $j$ in the chosen component, that motion cannot cover positive area of this disk. Reject a component selection when some test disk cannot be covered. Apply the disk comparison again with the remaining support pairs.

A second search for disks builds a tree. Starting at a point $x$, for each possible image $y$ look for a competing source point with the same image. Recurse on its other options. If every branch terminates with all other choices blocked, the collected centers suggest an area witness. The tree is accepted only after the same simultaneous integer disk check. Together these tests leave 15 tuples. Each concerns the six labels in the illustration.

## 3. Spatial and boundary propagation

[grid.cpp](grid.cpp) retains an outer approximation to the possible interiors of each piece in each assembly. At resolutions 400 and 800 per unit it uses a disk of radius slightly over 0.71 pixel around each pixel center, covering the whole pixel. It drops a label when the image cannot meet any pixel still carrying that label. If the whole mapped pixel lies in the residual region and every possible destination there has only that label, every competing label can be removed from the source pixel. Apply both directions. An interior pixel with no label is impossible.

A pixel inside the region with only label $i$ pins that piece to its component of the allowed pixels. A connected open set meets a 4-connected set of open pixels. A path through a grid corner can be perturbed in the open set, avoiding corner-only steps. Thus other components can be dropped. All pixel transformations use integer bounds enclosing rounding error. The two resolutions leave 13 and then 12 tuples.

[rim.cpp](rim.cpp) checks boundary neighborhoods. For a point $x$ and a proposed motion $i$, write $y=g_i(x)$. If $y$ lies strictly outside the opposite region, this choice is blocked on a neighborhood. It is also blocked if a different motion $h$ maps a point $z$ strictly inside the first region to $y$, and every alternative to $h$ there is already blocked. Indeed a neighborhood of $z$ must then move by $h$, which occupies a neighborhood of $y$. Distinct isometries cannot agree on an open set. These implications are iterated to a finite depth, allowing unknowns at the cutoff. Enclosures grow by twice the previous coordinate error plus 16 scaled units on every map.

A boundary point with no available label gives a contradiction on a one-sided neighborhood. Also, two different Jordan pieces cannot be forced on alternating arcs of the same simple outer boundary, by planar separation. [rim.py](rim.py) extracts the loops from exact edges. The exclusion in this run is the former kind, a neighborhood with no available label in layout 7111. The remaining 11 tuples have passed these necessary tests only. No partition realizing any of them has been verified.
