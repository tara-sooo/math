# All seven ordinary square chart families at small individual tilts

This is an **orientation-restricted** 3-core exclusion, not a general triangle–square proof. Use the exact seven closed chart families for ordinary tip poses and the direct verifier of [the first square chart paper](square_open_apex_incidence_and_zero_corner.md). In the notation of that paper, no witness can have
\[
       \max_{i=0,1,2}\left|\sqrt3\tan(t_i/2)\right|\le 0.226 .
\]
In particular at least one transported cone is tilted by **more than \(2\arctan(0.226/\sqrt3)\), about \(14.86804^\circ\)**, from that slot's own chart reference (the radius to its counted single corner, the radius to the midpoint of its counted pair, or the outward side normal for a zero chart). These are individual normalized angles relative to the actual square and the slot's incidence, not differences of the three motion angles; their chart references need not agree.

The fixed source is [check_square_open_apices.cpp](check_square_open_apices.cpp) at **f22a09608de63aef9bef0c87b26b09609206016e**. Compile as in the original paper. In each of the seven chart tuples \((0,8,10),(0,9,11),(4,5,10),(4,8,10),(4,9,10),(8,8,10),(8,9,10)\) run all eight determinant masks with no process partition and the common angular cap 2260000 on scale \(10^7\):

~~~sh
g++ -std=c++17 -O3 check_square_open_apices.cpp -o open4
for c in '0 8 10' '0 9 11' '4 5 10' '4 8 10' '4 9 10' '8 8 10' '8 9 10'; do
  for s in 0 1 2 3 4 5 6 7; do ./open4 "$s" 0 1 2260000 $c || exit 1; done
done
~~~

The [56 full per-chart rows](square_small_tilt_runs.txt), sorted for reading, are fixed at **11e25de1a9ee518cfaad68087868cfafec15b668**. Their sum is **276,913,546 visits, 4,541,371 simple geometric rejects, 20,403,727 one-misses, 113,511,703 other local rejects, zero survivors; maximum depth 58**. The ordered charts and sign tuples are unique and each complete tree satisfies nodes plus one equals twice its total terminal count. This was a fresh run of the original verifier, not a rescaling of the earlier two zero-corner charts. At the stated angular bound no extra positive supporting-leg branch is hidden: a positive supporting leg would require at least the pair-chart extremal \(30^\circ\), and the singleton extremal angle is \(75^\circ\). One need not assume positive separation from the square boundary for the associated ordinary closed-chart limits. No claim about unrestricted orientations follows from this computation alone.
