# Nonconvex patches of the square and triangle dodecagon

Start with a unit regular hexagon divided into six equilateral triangles about its center. Put a unit square on every side, and fill the six gaps with unit equilateral triangles. The result is a regular dodecagon of unit side. A patch may consist of **any union of whole cells** forming a polygonal disk. Use any number of these patches to form the dodecagon P strip. On the pentagon side use one straight cut and a T strip as in the [diagonal calculation](diagonals/README.md). Count the connected polygonal pieces of their direct PT overlay. Each piece belongs to one copy of a pentagon part and one copy of a patch.

| Translation period in dodecagon side units | Possible row orders | Certified lower bound |
| ---: | ---: | ---: |
| 3 | 6 | 12 |
| 6 | 2 | 14 |

These are lower bounds. No attainment claim is needed to exclude nine. Run `python rosette.py` in this directory with Python 3.10+ and assertions enabled. The code uses the exact arithmetic and all eight centered pentagon rows of the parent calculation.

## Why these are the only periods

Restore the internal cell edges of the patches. Every polygon touching the horizontal rim along an edge contributes a whole unit edge, so the period is integral. At a rim joint there must be either two squares or three equilateral triangles. A square forces an uninterrupted row of squares. Two consecutive rim triangles force the intervening inverted triangle. These alternatives produce complete layers whose other edge is a straight line. Repeat on that line. Each layer uses either $p$ squares or $2p$ triangles, so $p$ divides six. The crossing inequality $p>12/5$ leaves 3 and 6. There are $6/p$ layers of each type.

Two successive layers may slide relative to one another. If the grids on their common line fail to coincide, no patch can cross it. Indeed, a patch crossing the line in its interior has cells with a shared segment there. In the original dodecagon two cells with such a contact share a full unit edge. Thus the layers separate into aligned blocks, with a free horizontal slide per block. A triangle layer changes the offset of the grid by half a side.

## A relaxed covering problem

Fix a block and its phase. For each individual pentagon tile in the overlap, list the copies of block cells it meets in positive area. A single output piece can meet cells only if all those cells are images of distinct cells of the original dodecagon under one common isometry. For a lower bound, allow any such subset and forget connectivity, coverage of the dodecagon and all consistency between choices for different pieces.

To compute the allowed sets, choose one target cell in repeat zero as an anchor. Match all possible source cells to it. The linear maps are rotations by multiples of 30 degrees with optional reflection, since all source and target edges have those directions. The translation is fixed by matching the lexicographically first vertices in coefficient coordinates after the linear action. For each motion, retain every target cell that is an exact image of a source cell. Repeats outside $[-2,2]$ cannot occur together with the anchor by the diameter bound. Dropping subsets of larger allowed sets preserves the optimum of the relaxation.

The recursion in `score_function` chooses an uncovered cell, tries every allowed patch containing it and minimizes one plus the cost for the remaining cells. Translate the repeat indices relative to the chosen anchor. Sum these costs over individual pentagon tiles.

## All real slides

The projected interval tests of [count.py](count.py) give open rational subintervals of phase on which each intersection is guaranteed to have positive area. For a lower bound keep only those guaranteed incidences. The score is monotone under addition of incidences. The active set anywhere strictly between consecutive endpoints contains the set at either endpoint, so endpoints together with 0 and 1 suffice. For offsets, in the normalization of the parent note the overlap lies within absolute longitudinal coordinates 5 on both strips. All tested pentagon half-periods exceed 1 and the dodecagon period exceeds 1. The program checks that the pentagon tiles start to the right of $-1$ and end before six half-periods. Each block cell starts at a nonnegative coordinate and ends before two periods. Thus indices from $-6$ to 6 more than suffice.

For each layer order the outer recursion minimizes over all splits into consecutive aligned blocks, adding the independent minima for the blocks. Both tilts and every centered pentagon tiling that admits a crossing are tested. The calculation uses 8 such row/tilt cases for period 3 and 12 for period 6.
