# Five convex dodecagon parts with at most one interior junction

This is a separate check on the general [crossing bound](../CROSSINGS.md). Use PT with one straight pentagon cut, so the pentagon must be split on a diagonal. Split the dodecagon into five convex parts on its original diagonals. With **at most one interior junction** this requires **at least 11** output cells. The general bound already gives 10 without the junction limit.

| Interior junction | Subdivisions | Pass the P angle test | Admit a P strip above the cutoff | Oriented rows after normalization | Row and tilt cases |
| --- | ---: | ---: | ---: | ---: | ---: |
| None | 1,477 | 1,346 | 0 | 0 | 0 |
| T | 21,046 | 18,789 | 49 | 256 | 512 |
| Other | 3,878 | 3,073 | 11 | 110 | 220 |
| Total | 26,401 | 23,208 | 60 | 366 | 732 |

The last two columns count the two runs independently. Rows common to both runs could be counted twice. Subdivisions are reduced modulo the dihedral group before the strip search.

## Enumeration

Without a junction use four noncrossing chords. With a T-junction remove the stem. The remaining partition has four parts and no interior junction, and the stem can be restored by a straight cut of one face. For any other junction start from all its rays. Its degree is three, four or five by Euler's formula. Suppress the center of a straight sector in the corresponding face. Complete to five faces with chords joining original tips. There can be no other type of edge since the only internal vertex has already been assigned all its rays.

The first pass of [the P search](README.md) checks feasibility. For each of the 60 surviving inputs a second pass lists all completed rows. In a partial packing with no sharp gap the exact filled-band identity is checked, and an independent translation is allowed above that band. In the second pass the beginning of each such block is marked in the output.

## Counting

The checker first verifies that the periods in side units belong to the following list. In each row all coordinates multiplied by 48 are in either $\mathbb Z[\sqrt3]$ or $\sqrt2\,\mathbb Z[\sqrt3]$, using the same choice as its period. This is checked for every coordinate.

| Period in side units | T-junction cases | Other junction cases | Certified lower bound across cases |
| --- | ---: | ---: | ---: |
| $1+\sqrt3$ | 328 | 160 | 11 |
| $3+\sqrt3$ | 136 | 52 | 12 |
| $\sqrt2+\sqrt6$ | 8 | 0 | 13 |
| $(3\sqrt2+\sqrt6)/2$ | 40 | 8 | 11 |

Reflect each row horizontally and vertically in all combinations to restore every choice of rim and face. Within a freely translatable block anchor at a lowest vertex and reduce the leftmost coordinate of every tile modulo the period. Duplicate removal only compares identical point cycles up to shifts of their starting indices, tile order and these translations.

The crossing condition forces the longest pentagon T half-period since $3/p>\phi s/2$ for every physical period $p$ listed above. Use both tilts and the [rational phase sweep](../README.md#4-real-phases-and-counting) for the standard pentagon strip. Sum separate lower bounds for freely translatable blocks. The bounds require no common phase assumption between blocks.

## Reproduction

Run from this directory with the prerequisites in [the four-part note](README.md). The first pass can take several CPU minutes. For parallel runs each input shard needs the same initial 314 lines followed by a subset of complete six-line records. Concatenate the results before selection.

```sh
set -eu
work=$(mktemp -d)
g++ -std=c++17 -O3 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all pack.cpp -o "$work/p"
for group in chords stem fan
do
    python five_cases.py "$group" > "$work/$group.in"
    "$work/p" < "$work/$group.in" > "$work/$group.hits"
done
test ! -s "$work/chords.hits"
for group in stem fan
do
    python five_cases.py select "$work/$group.in" "$work/$group.hits" > "$work/$group.short"
    "$work/p" --rows < "$work/$group.short" > "$work/$group.rows"
    python ../fivecheck.py "$group" "$work/$group.rows"
done
```
