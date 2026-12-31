# Checkpoint 06: one connected replacement polygon contains the entire old H in both parents

**Still a partial construction, not a nine-piece dissection.** The previous corner-preserving constructions left open whether an actual connected new piece could take all of the omitted old H in both assemblies. Here a single new piece does so, including its boundary. Other regions still have uncovered area.

![The two assemblies with all of H assigned to B](wholeH39.svg)

## Exactly what is covered

Use row 7, phase 39/50 and the previously specified B,C,F,I,J motions; leave A,D,E,G fixed. The five new pieces B,C,F,I,J have respectively 24,6,6,16,8 vertices. Each is a simple polygonal Jordan disk and is rigidly transported to its counterpart. All nine are contained and interior-disjoint on each side. Their five new polygon descriptions comprise the [exact finite selector data](core_wholeH39.json); the corresponding old coordinates and motions are reconstructed by the checker.

Let Hs and Ht be the old closed quadrilaterals in the pentagonal and dodecagonal parents. The new B contains both Hs and the **inverse image of Ht under B's fixed motion**. These are disjoint regions of the *same connected polygon* B, not copies of one another under that motion. Each of Hs and Ht has area about 0.09407112020841638. So the omitted H is completely absorbed in both assemblies, not merely at the four vertices or almost everywhere.

The five moving pieces have area 1.4058511001404104 together, out of the old six-piece variable area 1.6607140598864993. The remaining holes are outside H and total **0.2548629597460888 per parent** (each full parent has area 3). This is not an improvement on the smaller-gap packs in [checkpoint 05](CHECKPOINT-05.md); it achieves a different structural property. All five original labels retain positive area from their own old source pieces, but the full 1/50 centered cores remain only for B,C,I,J.

## Why moving the F center is necessary for this fixed choice of motions

Let P be the homothetic 1/1000 copy of old F about the average of its four vertices, of area about 4.65509049352×10⁻⁷. With the five motions held fixed, Q = inverse(gB) gF(P) lies strictly inside old source H. Applying any of C,F,I,J to Q lands it strictly apart from **every** eligible one of the six target regions. Therefore if a complete allocation used these five specified motions and the four fixed pieces, it would have to assign Q to B; the target region gB(Q) is then unavailable to F for P. In particular preserving all of the old F center cannot give a full allocation with these fixed motions. This explains why keeping every old center, as in the 90.895% variable-region packing, is not a sound constraint for a finish. It does not rule out nine with the same motions if that constraint is dropped, let alone nine with arbitrary motions.

## Independent checks

The constructive replay uses exact triangle clipping and positive-area comparisons. The independent replay instead verifies that no segment of B's possibly concave boundary cuts the open convex H, and finds winding number one at an exact interior reference point. Taking closures gives inclusion of the whole H. It applies this check separately to both assemblies, finds that the two preimages have disjoint coordinate boxes, and checks the cyclic boundaries/rigid maps and the absence of interior overlaps with every other piece.

Run from this directory, using the pure-Python algebraic field already in the research branch:

```sh
python3 whole_h39_exact.py .. core_wholeH39.json
python3 audit_wholeH39.py .. core_wholeH39.json
python3 forced_F_core39.py ..
# Optional rendering (all geometric checks are completed before plotting):
python3 whole_h39_exact.py .. core_wholeH39.json --svg /tmp/wholeH39.svg
```

The goal remains either a closed nine-piece cover on both sides or an unrestricted proof of impossibility; this checkpoint is neither.
