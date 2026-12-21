# Triangle–hexagon: a triangle tip must penetrate a hexagon corner lobe

Let S be the triangle with vertices v_i=(1+i)ω^i (ω=exp(2πi/3)), and let T be the unit-circumradius regular hexagon with a vertex at 1. Set r=√3/2, the hexagon inradius. The areas agree. Each of three candidate isometries may be either direct or reversing. A *fractional allocation* means nonnegative submeasures of area on S whose sum is area on S and whose pushforwards by the respective maps sum to area on T.

**Theorem.** For any fractional allocation there is a triangle tip whose unique legal image lies *strictly outside* the closed incircle disk of T. In fact max_i |f_i(v_i)|≥r+δ for some pose-independent δ>0 if any such allocations exist. For every pose with all three tip images in the closed incircle disk there is an open Hall obstruction of rank ≤3. No assumptions about compact-piece boundaries, motion signs or rotations are made.

This is an obstruction on poses, not a proof that triangle and hexagon are never fractionally transportable with three maps. The uniform bound away from all true vertices in [the separate true-vertex-anchor result](triangle_hexagon_vertex_anchors_all_angles.md) is complementary: it need not be witnessed by the same tip.

## Circle saturation and pinning

Solid coverage is necessary for a fractional allocation. As triangle side √6 and altitude 3/√2 both exceed the diameter 2 of T, each source vertex has precisely one legal map after relabeling; the other maps do not reach it. Its full 60-degree germ is compulsory. Let y_i=f_i(v_i); its image triangle lies in the 60-degree cone W_i with apex y_i and axis the inward image bisector. Conversely T∩W_i=T∩f_i(S) because no target point can be farther from y_i than the altitude of the triangle. In particular the three cones cover the hexagon.

For a radius-r circle and an apex y with |y|<r, the argument of r exp(iθ)−y has angular derivative
`
(r²−r Re(y exp(−iθ)))/(r²+|y|²−2r Re(y exp(−iθ))) > 1/2.
`
Its value at |y|=r is 1/2 away from the apex. Thus a fixed aperture π/3 covers a forward arc of angular length <2π/3 for an interior apex and at most 2π/3 for a boundary apex, apart from the latter apex singleton. In the boundary case the available ray directions form one open semicircle; intersection with an aperture π/3 gives at most one forward interval. Assuming all |y_i|≤r, the full incircle lies in T, so the three arcs must saturate: every |y_i|=r, and the closed forward arcs J_i of length 2π/3 partition the incircle. Relative-interior points of J_i are in the open cone W_i (no cone's own apex is in the interior of its own forward arc). 

At least one junction of these arcs must be a tangency of the incircle with a hexagon side. Indeed, otherwise all junctions have neighborhoods inside T, hence covered by W_i. Away from the junctions, every incircle point is in an open cone. Compactness then gives a neighborhood of the entire incircle in the union of the three cones, regardless of whether the points in that neighborhood belong to T. In particular a concentric circle of slightly larger radius is covered. But all three apexes are strictly inside this larger circle and the three forward arc lengths are *strictly* less than 2π/3, a contradiction. The three junctions are spaced by 2π/3, and the hexagon tangencies are invariant under that rotation. Thus **all three** junctions and also the three forward-arc midpoints are side tangencies.

Conjugating the hosts by their symmetries, choose the arc mid-angles a_i=π/6+2πi/3 and label the three source tips in that order (S has all six vertex permutations). Each cone realizing J_i has a single parameter t_i∈[-π/3,π/3], with
`
y_i = −r exp(i a_i+2i t_i),    inward axis direction = exp(i a_i+i t_i).
`
In fact the apex on the complementary closed arc has argument a_i+π+2t_i, and directed chords from that apex to the two arc endpoints give the boundary rays, by the inscribed angle identity (or the difference-of-exponentials formula). At either parameter endpoint the tangent ray is the one-sided limit of these chords, which is required to obtain the whole forward arc. Conversely these formulas include every choice. With σ_i=±, C_+(z)=z, C_-(z)=conj(z), the exact map is
`
f_i(z)=y_i+exp(i a_i+i t_i) conj(C_{σ_i}(−v_i/√2)) C_{σ_i}(z−v_i).
`
This reduction uses only solid geometry; in particular it does not posit that arbitrary allocations have nice boundary traces.

## Exhausting the continuous boxes by negative certificates

[The fixed-point checker](triangle_hexagon_incircle_anchor_stratum.py), immutable source commit `d5772ef03d1c3bcafeb74aeaf392f771674fc652`, implements the four strict open Hall predicates and dyadic verification proved in §§2–3 of [the true-vertex-anchor note](triangle_hexagon_vertex_anchors_all_angles.md). The apex-specific unique true-vertex predicate is **not** used. The generic two-to-one and three-to-two fork tests retain strict legal, absent and distinct-node checks. Endpoint parameters, signs, and all orientations are present.

For the new geometry we detail the only changes to the error bounds. Parameterize s_i=tan(t_i/2)∈[-1/√3,1/√3]⊂[-0.578,0.578]. Doubled parameter angle 2t_i appears only in y_i. The fixed tilt-free unit exp(i a_i) is stored with error <2 units in B=2^22. With w=exp(i t_i) at the rational box center, the Cayley formula, the basis −v_i/√2, and two rounded complex products again give <40 units linear-part error. The anchor is computed as −(√3/2) exp(i a_i) w² via two rounded multiplications, multiplication by bounded r and component floors; its Euclidean error is <16 units. Norms, support gaps, and the int64 upper bounds from the earlier certificate continue to hold (in particular the fixed-center mapping error is <400 and support error <160 units). For a parameter box of width d=(h−l)/B, the true angle varies from the center by at most d, so both |ΔQ|≤d and |Δy|≤2rd. For the inverse the same estimate follows by first moving the anchor and then the inverse linear part. In `rad` the old variation bound uses
`
||stored input−stored anchor||₁ + 2 + 700/B
`
instead of its counterpart without 2. This covers both the anchor variation and the fixed-anchor rounding; the separate additive tolerance 700 per edge covers the fixed-center computation and support test. No floating-point trigonometry is evaluated by the checker.

One root box per sign pattern suffices. The table records split boxes and terminal boxes of the three types actually needed. No unresolved leaf was reached.

|sign mask|splits|uncovered|two-to-one|fork|depth|
|---:|---:|---:|---:|---:|---:|
|0|27326|7522|19803|2|19|
|1|29048|8550|20499|0|19|
|2|29356|8367|20990|0|18|
|3|31704|8593|23095|17|18|
|4|29734|8143|21592|0|18|
|5|31762|8703|23057|3|18|
|6|30940|7933|23008|0|18|
|7|31231|6606|24626|0|19|
|all|241101|64417|176670|22|19|

The total of 241109 leaves equals 241101 splits plus eight roots. Independently of the numeric size of any slack, the absence of fractional poses on the entire closed-incircle stratum gives a positive uniform overshoot r+δ: as in §4 of the separate note, relabel by the unique tip owners, take a convergent subsequence in the bounded pose space, and pass the three dominated source submeasures and their pushforwards weakly to the limit. If all maxima could tend down to r, the limit would be an excluded fractional pose. No value for δ or conclusion about a single prescribed tip is asserted.
