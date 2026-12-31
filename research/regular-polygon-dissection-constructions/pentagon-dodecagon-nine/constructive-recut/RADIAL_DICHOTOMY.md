# A common fixed-center obstruction and a two-piece rigidity dichotomy

This is a necessary condition for any exact pentagon–dodecagon dissection, **not** a proof that nine pieces are impossible.

## 1. No common pole for all motions, even with arbitrarily many pieces

Normalize both polygons to area one. Suppose every rigid motion in a dissection sends a point O to the same point P (neither need belong to a parent). Integration over the pieces gives equality of all radial moments about O and P. This uses only measurable pieces and area-disjoint full coverage.

For an area-one regular n-gon centered at its centroid, write t=tan(π/n), r²=1/(nt), and M_j for the mean of |x|^j. Integrating its radial function r sec θ over the n sectors gives
```
M_2 = r²(1+t²/3)/2,     M_4 = r⁴(1+2t²/3+t⁴/5)/3.
```
For either parent let v be the vector from its centroid to its proposed pole. Rotation symmetry gives E(X)=0, E(|X|²X)=0 and E(XXᵀ)=(M₂/2)Id. Consequently
```
E|X−v|² = M₂ + |v|²,
E|X−v|⁴ = M₄ + 4M₂|v|² + |v|⁴.
```
Let (a,c) be the two centered moments for the pentagon, (b,d) those of the dodecagon. Using tan²(π/5)=5−2√5 and tan(π/12)=2−√3 gives
```
a²=(25+2√5)/1125,  c=8/225,
b=(4+√3)/36,        d=(17+6√3)/810.
```
If the second moments at the proposed poles agree, their common value s is at least max(a,b). Equating the fourth moments gives 2s(a−b)=3(a²−b²)−(c−d). But a>b and (c−d)−(a−b)(a+3b)>1/20000. This forces s<a, a contradiction. All strict radical inequalities are checked with transparent rational intervals by `python3 no_common_center.py`.

## 2. A structural alternative for any list of dissection motions

Suppose there are at least two **distinct isometries** of each orientation sign, and every pair g_i⁻¹g_j has finite order. Normalize by composing every motion on the left by g₀⁻¹, where g₀ is one of those motions. The normalized list contains a nonidentity rotation R and at least two distinct reflections S,T. For every such rotation and reflection, SR has finite order and reverses orientation, so SR is itself a reflection and (SR)²=Id. Thus SRS=R⁻¹. Their unique centers show that S fixes the center of R. Every rotation center is therefore on both reflection axes. Since the axes are distinct and share a point, their intersection consists of exactly one point O. All rotations and all reflections fix O. In the original coordinates every move sends O to g₀(O), contradicting §1.

Hence for arbitrary finite dissections of these regular polygons, **if each orientation sign occurs in at least two distinct maps, some pair has relative isometry of infinite order**. Repetition of a map for disconnected pieces does not count twice. The one-parity and one-distinct-map-on-one-side cases are not excluded.

## 3. The pieces of such a pair are forced by the others

This holds for any bounded polygonal parents. Freeze all other pieces and both remaining motions f,g. In the source plane let U be the remaining source and T=f⁻¹(remaining target). If P denotes the piece assigned g and h=f⁻¹g, then up to null sets
```
1_T = 1_U − 1_P + 1_P ∘ h⁻¹.
```
For two solutions the difference d of their P indicators is compactly supported, polygonally piecewise constant and h-invariant almost everywhere. If nonzero on positive area, the regular closure of one of its nonzero sign regions is a nonempty bounded polygonal set with interior, invariant as an exact closed set under h. A nonzero translation or glide reflection does not preserve any such bounded set. An infinite-order rotation would carry a nondegenerate straight boundary edge into infinitely many directions, impossible for a finite polygonal boundary. Thus, if h has infinite order, d=0 almost everywhere. For Jordan closed disks this gives literal equality by regular closure.

The argument does not prove existence of the two-piece allocation; it only proves uniqueness when one exists. For a relative translation by a nonzero vector a, the formula also constructs it: 1_P(x)=Σ_{n≥0}(1_U(x−na)−1_T(x−na)). On bounded parents one tests 0≤1_P≤1_U and a full extra period past the projected support to rule out a nonzero tail.

## 4. Stronger mixed-sign conclusion: the forced pair has escaping orbits

The finite-order assumption on the positive rotations in §2 is unnecessary. Suppose instead that no relative isometry is a nonzero translation or a nonzero glide reflection. All distinct same-sign relatives are rotations, without any assumption on their angle; all mixed-sign relatives are ordinary line reflections. The argument SRS=R⁻¹ applies because **SR** is a line reflection (not because R has finite order). With two distinct maps of each orientation sign it again gives a forbidden common pole. Hence **some relative motion is a nonzero translation or a nonzero glide reflection**. This strengthens §2 for every dissection of the two parents, including a putative nine-piece one.

For either escaping relative motion h, the unique candidate indicator for the second of the two specified maps is
```
1_P(x) = Σ_{n≥0} (1_U(h⁻ⁿx) − 1_T(h⁻ⁿx)).
```
Each sum is pointwise finite by boundedness. For a glide reflection, h² is a nonzero translation; its axial coordinate increases by a fixed nonzero amount per step. On the strip containing the parent supports plus a full extra forward axial period, one needs only finitely many iterates. Checking 0≤1_P≤1_U there and zero tail constructs a polygonal allocation when it exists. Its Jordan property is a separate test.

## 5. Every orientation pattern: a nonzero translation lies in a uniformly short word

Let a_i=g₀⁻¹g_i; their generated group has no common fixed point by §1. In the generating set consisting of the a_i and their inverses, a nonzero translation occurs in a word of length at most six. A translation or glide generator gives it in one or two steps. If two rotation generators R,S have distinct centers, their commutator is a nonidentity translation: its linear part is trivial since plane rotations commute, and commuting nontrivial rotations would preserve each other's unique center. If a mirror F misses a rotation center, RF is not a reflection (otherwise FRF=R⁻¹ would force that center onto the mirror); its square is a nonzero translation. If all generators are reflections, parallel distinct mirrors yield a direct translation. Otherwise some three mirror lines are not concurrent, since all generators cannot share a fixed point. F₁F₂F₃ is then a nonzero glide reflection: if it were a reflection K, the equal nonidentity rotations F₁F₂=KF₃ would force their unique center onto all three original lines. The square takes six steps.

If instead **every pairwise relative** h_ij=g_i⁻¹g_j counts as one generator, the length bound is four. If no single h_ij is a nonzero translation or glide, §4 leaves only (i) all motions of one orientation, or (ii) precisely one distinct motion of one sign. In case (i), fixing any reference gives two relative rotations with distinct centers, as otherwise all motions would have a common pole. Their commutator is a nonzero translation in four relative steps. In (ii), choosing the single minority motion as reference makes every other relative a line reflection. If two axes are parallel a same-sign relative is a nonzero translation already. Otherwise, some triple of axes i,j,k has distinct intersections of i with j and k. The two rotations a_i a_j=h_ij and a_i a_k=h_ik have different centers; take their commutator.

These global short-word facts concern the **plane isometry group**. They do not certify that intermediate points of such a word lie in allowed physical pieces, and they do not, alone, prove that nine pieces are impossible.

## 6. No common source line can move to a single target line; the translation subgroup spans the plane

A distinct obstruction holds even if neither line is oriented: no source line L and target line M satisfy g_i(L)=M for every piece. Write a centered regular parent's random point as X, a unit normal to the line as v, and its signed line offset as t. For n=5,12 and each k≤4 the n-fold rotational average of (v·X)^k at each fixed radius agrees with its full angular average: all its nonconstant Fourier frequencies have magnitude at most four. In particular E(v·X)=E(v·X)^3=0, E(v·X)^2=a/2 and E(v·X)^4=3c/8 (replace a,c by b,d for the dodecagon). Equating the second and fourth **unsigned distances** to the proposed lines is necessary even when a piece reverses the normal. The common second moment s=a/2+t² is at least a/2. After substitution the fourth moment is s²+2as−5a²/4+3c/8, so equality forces
```
s=5(a+b)/8−3(c−d)/(16(a−b)).
```
The same rational isolating intervals used in §1 give 3(c−d)>(a−b)(2a+10b). Thus s<a/2, a contradiction. Source and target line normals need not agree.

By §5 the normalized group G=〈g₀⁻¹g_i〉 contains a nonzero translation. Its translation displacement vectors cannot all be parallel to one line direction D. Otherwise conjugation shows that every linear part preserves D, so every element induces an isometry on the one-dimensional normal quotient ℝ²/D. The quotient action cannot contain a nonzero translation: the square of any lift would have identity linear part (each block on D and its normal is a sign) and nonzero normal displacement. A subgroup of the line isometry group without a nonzero translation fixes a point, since any two distinct point reflections would compose to a translation. Its fixed point gives a G-invariant affine line L parallel to D, whence all g_i(L)=g₀(L), contrary to the moment calculation. In particular **two linearly independent translations lie in G**, for any finite exact pentagon–dodecagon dissection. This is a group-theoretic necessity, not an assertion that either group word is a physical sequence of admissible cut moves, nor a nine-piece lower bound.
