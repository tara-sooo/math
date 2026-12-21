# A shorter local obstruction for the triangle and hexagon

**Claim.** For every triple of motions there is a strict open Hall obstruction using at most three sites on the larger-demand side, in one tag or the other. Outside the case of two tips mapped to the same hexagon vertex, two sites suffice. We do not assert that three are ever necessary.

Follow [the proof of the four-component bound](interior.md) through the geometric reductions. Failure of the two closed covers gives a one-site obstruction on an open disk. Everything through the wing count, the apex restrictions and the reach inequalities is necessary for those two covers alone. In particular coverage of the tip sectors follows from the other source masks missing their neighborhoods.

Run the [reduced replay](replay_small.py) from this directory with Python 3 and a C++17 compiler. It reads both committed verifiers, replaces the local tests as specified below in a temporary directory and recompiles. For example run:

~~~sh
JOBS=8 python3 replay_small.py
~~~

One worker suffices for correctness. The [output](replay_small.txt) uses the column conventions of the two source verifiers. It has no unresolved leaves in any of the 20 rows. This checks a weaker set of rejection rules on the full parameter space. It shares all box estimates and the arithmetic of the two verifiers.

* The interior calculation, all tangent cases, and the double cases at separations 1, 2 and 3 use only misses and the two-site test. The two points with unique legal returns to one root are distinct, since coincidence would give two legal returns at the same point. Strict interior and exterior tests give two disjoint small disks which would have to fit in a single disk of the same radius.
* Only the double case at separation zero also allows a single fork. From an interior root $z$ at most two options are not certified exterior. For each such label $i$, the test certifies at the opposite point $w_i$ a return by a different label to an interior point $x_i$, whose other two steps miss strictly. This includes the case where $w_i$ itself has uncertain membership. Perturb $z$ in a sufficiently small open neighborhood so that all actual images are off the host boundaries and all the strict tests persist. Discard exterior options. If none remains, there is a miss. Each remaining $x_i$ is different from $z$ since the step of $z$ under $i$ is legal and that of $x_i$ under $i$ is not. Pick one such $x_i$ for each distinct remaining opposite point. Different opposite points give different $x_i$ by uniqueness of the outgoing option. Thus with $k\le2$ distinct images we have $k+1$ distinct interior sites all of whose legal options lead to those $k$ images. Equal small disks give the required strict open violation. This reasoning does not require an independence assumption on the possible coincidences of words.

The replay omits the recursive test entirely. Consequently none of the deeper search mechanisms, seam recurrence assumptions or topology of the connected components is needed to rule out fractional transport for this pair. The compact application still uses the elementary component regularization.
