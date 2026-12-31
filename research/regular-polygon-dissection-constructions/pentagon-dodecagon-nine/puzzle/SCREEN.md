# Two further searches with changed materials

These are numerical searches. The [certificate for intact ten-cell materials](README.md) is separate.

With Python 3.10+ and g++ run `python3 screen.py 6` for six simultaneous workers, or omit the integer to run sequentially. No third-party geometry package is used. The run described here used batches of the same inputs.

| Input generation | Inventories | Search nodes | Terminal layouts including symmetries | Candidate flags |
| --- | ---: | ---: | ---: | ---: |
| Contact and intermediate phases | 170 | 16272945 | 119256 | 0 |
| One new straight cut | 410 | 20180475 | 390048 | 0 |

Both searches returned at least one terminal layout on each side of every input. No internal search state stopped without either a pruning condition or an angular gap.

* `more.py` takes the sweep samples of the original PT rows with lower count at most 12. It rounds phase values to twelve decimal places, skips the duplicate period endpoint and clips numerically. The retained samples have 10, 11 or 12 cells in 7, 46 and 117 cases respectively.
* `data.py` generates the seven ten-cell materials at the contact and interior values of the [recut calculation](../recut/README.md). For each use both placements of the cap on the pentagon side and both placements of the pair of dodecagon parts on the other side. `extra.py` considers splitting one cell on a diagonal or extending the line of a neighboring edge having an endpoint on that cell. It keeps both parts and leaves the other nine intact. The filter uses sorted rounded distance signatures for deduplication. The inventory counts after this filter are 196 diagonals and 214 extensions. The first pentagon placements account for 295 cases. The other placements and the dodecagon side supply 115 further cases.
* `tile.cpp` enumerates corner fillings of both parents, allowing either face and discarding overlaps. A joined piece requires the same relative motion between its adjacent members in both assemblies. The first tree stores every such adjacency seen in any leaf. A leaf of the second tree raises a flag if at least $n-9$ of its adjacencies occur in that pool. This is a relaxation, since the first-tree matches need not be simultaneous. A flag would require reconstruction and exact verification.

The numerical screens use geometric tolerances, angle and relative-pose rounding, and selected cut lines. They give no impossibility result for those materials or for other dissections.
