# Follow-up 07: the complementary annulus excludes uniform signs and reduces the mixed rotation to order twelve

2026-12-06 JST. Parent independent audit c7dea3338bd7d696b4dd00f290f4565ab7717fa2.
Compression pin 7c6333b9a859903d23d6d8aa7310a9a4ff391139; formalization pin 8509c389cb7720d36a5f81702d9fdb00ebf4b394.

## 1. Result and scope

Use the remaining regime of FOLLOWUP-06-GENUS-ONE.md: all refined exterior transports preserve orientation, their regular neighborhood N has orientable genus one in the closed boundary-annulus surface Mhat, and exactly two exterior endpoint classes have nonidentity rotational holonomy. They belong to the same annular unicyclic actual corner component and have inverse holonomies up to conjugation. All original Jordan disk, exact closed cover, disjoint ambient interior and reflection hypotheses remain unchanged. The new arguments are conditional on the established preceding reductions, which use R4 finite residual saturation and the synchronized actual diagram. No model/cover/pairing enumeration is used.

We prove:
- The entire remaining uniform-determinant family (infinite relative rotation group) is impossible. No algebraic condition on its multipliers is needed.
- In the remaining mixed-sign family, the relative preserving rotation has order EXACTLY 12, not merely 12 modulo 24.
- Both nonidentity endpoint holonomies in this last family are half-turns, not quarter-turns.

The key is to work on Mhat, retaining the actual complement of the exterior band neighborhood, rather than trying to extend the punctured-torus rotation system by declaring both punctures removable.

## 2. The complementary annulus is forced

Recall the surface construction of FOLLOWUP-04-ENDPOINT-SURFACE.md and the graph map of FOLLOWUP-05-MIXED-INFINITE.md. The three piece boundary annuli are glued along their actual seams in each placement. The two exterior circles are capped. This gives Mhat of Euler characteristic -2, orientable genus 2 for uniform signs, nonorientable genus 4 for mixed signs. The map

    q : Mhat -> Theta

collapses each placement-level seam network and cap to one vertex, and maps the second coordinate of each piece annulus along its associated one of the three edges of Theta. Its map on fundamental groups is onto: the two level networks are connected, so one can lift each loop given by one edge and the inverse of a reference edge, using connecting paths in the levels. The actual linear motions define a representation of graph loops in the relative linear group H, onto H. The gauge after alignment of S by an actual relative word does not change the source-based graph loop products.

The neighborhood N is obtained from the two caps and the actual embedded exterior return bands. Its boundary circuits are exactly the endpoint classes. On each of its bands the graph map records the actual C/I itinerary, with I at a level mapped to a graph vertex. Thus linear holonomy of an oriented boundary circuit is exactly the product of the actual paired endpoint linear maps. Switching from one exterior interval endpoint flag to the next at a physical site contributes identity to the frame transition (not a geometric rotation of the ray). The angle formula from FOLLOWUP-04 computes this same holonomy using the changes of the ray directions. All orientation signs in this section are about loops, not an assertion that a path between different cap vertices defines a based group element.

Write C_j for the complementary compact surfaces (closures of components of Mhat minus N). Each has b_j>=1 boundary circles and Euler genus e_j>=0. The Euler formula, with e(N)=2 and e(Mhat)=4, is

    sum_j [2(b_j-1)+e_j] = 2.                         (1)

Nonidentity boundary holonomy rules out a disk complement at that boundary, since its loop is contractible and the representation extends to all of Mhat.

In the mixed-sign case a complementary Mobius band cannot supply such a boundary either. The orientation character of Mhat equals the determinant of the actual linear product, as proved in FOLLOWUP-06-PLANAR.md §2. Its core is one-sided, so its image is a reflection. The boundary is twice that core, and the square of a linear reflection is identity. This argument also works directly with the orientation local system of the piece annuli.

There are exactly two distinct nonidentity boundary circuits. A once-punctured torus or once-punctured Klein bottle has only one boundary and would consume the full budget (1), leaving the other nonidentity circuit bounding a disk. The option of two Mobius bands cannot supply either of the circuits. The only remaining option from (1) is therefore:

    The complement consists of one annulus A and disks.
    The two boundaries of A are exactly the two nonidentity
    endpoint classes.                                    (2)

This holds for both determinant patterns. The holonomy along the core gamma of A is nonidentity, since either boundary is freely homotopic to the core or its inverse. The statement does not require the annular corner component to equal A pointwise, nor a particular isotopy of the core to a polygon edge.

## 3. A relative duality fact used below

For a coefficient field k, in the orientable case the kernel of restriction

    H^1(Mhat;k) -> H^1(N;k)

is, under Poincare duality on the closed surface, the image of H_1(A;k). Indeed the kernel is the image of relative cohomology H^1(Mhat,N;k); excision (or relative dual cells in a triangulation respecting the subsurface boundaries) identifies it with the relative cohomology of the complement, and Poincare-Lefschetz duality identifies that with its H_1. The disk components have zero H_1. Thus any nonzero class in this kernel has Poincare dual a nonzero multiple of the core class [gamma]. The same statement holds mod 2 for a nonorientable Mhat.

For a nonorientable Mhat and odd characteristic k, use its orientation local system O_k in cohomology instead:

    ker[H^1(Mhat;O_k) -> H^1(N;O_k)]
      is dual to image[H_1(A;k) -> H_1(Mhat;k)].           (3)

Here the tensor of the orientation system with itself is the trivial system, so the homology coefficients in (3) are ordinary coefficients. The duality is natural for the inclusion of the complement. These are standard mod-field/locally twisted versions of surface duality; a triangulation relative to the boundary gives a finite chain proof if a general duality library is not used.

Every pair of graph-pulled-back untwisted cohomology classes has cup product zero, because Theta has no second cohomology. In the orientable case, evaluation of a class b on the homology dual of a is, up to a sign immaterial to zero, evaluation of a cup b on the fundamental class. Over F_2 this also holds on a nonorientable closed surface.

## 4. Exclude uniform determinant signs in their entirety

Suppose the original signs agree. Mhat is orientable and H is an abelian subgroup of SO(2), generated by the two relative rotations. The finite case was already excluded by the projected determinant argument (FOLLOWUP-05-SPLICE.md). If H is infinite, its finitely generated abelian structure supplies a nonzero homomorphism to Z, killing all finite-order elements. Compose with the graph linear representation and pull back to obtain

    alpha in H^1(Mhat;Q), alpha != 0.

Surjectivity of q_* and of the graph representation proves nonvanishing. After the actual T/S alignment all exterior side directions are rational angles in one frame. Every exterior band word preserves orientation and transports one such direction to another up to sign; its multiplier is a root of unity. Thus every loop in the spine of N has a multiplier of finite order, and alpha restricts to zero on N.

By (2) and §3, PD(alpha) is a nonzero rational multiple of [gamma]. For EVERY b in H^1(Theta;Q),

    0 = <alpha cup q^*b, [Mhat]>
      = +/- <q^*b, PD(alpha)>.

Therefore b evaluates to zero on q_*[gamma] for every graph rational class. As H_1(Theta;Z) is free abelian of rank two, the integer abelianization of the graph word q(gamma) is ZERO (not merely torsion). The linear representation into the abelian group H factors through this integer abelianization. Hence its value on gamma is identity, including the torsion rotation part. This contradicts (2).

This is a full exclusion of the uniform-sign family remaining after the earlier genus/holonomy reductions. It makes their separate torsion-order 6/12 field analysis unnecessary for this endgame. The argument uses the graph map and the actual complementary annulus, not a claim that inverse puncture holonomies by themselves extend a local system across each puncture.

## 5. Mixed signs: the core is 2-torsion in ordinary homology

Now Mhat is nonorientable. Cap the other boundary circles of N with the disk complements. Call the resulting genus-one surface with two boundary circles N0. Then Mhat is obtained by joining those two circles of the orientable N0 with A.

Orient N0. Its two oriented boundary loops sum to zero in ordinary H_1(N0;Z). Their images in the annulus are each a signed core generator. They have the SAME sign: if the signs were opposite, an orientation of A would be compatible with the orientation on N0 along both seams (boundary orientations must oppose along each glued circle), making the closed Mhat orientable. Equivalently the failure of orientability is exactly the mismatch at one of the two annular gluings. Consequently

    2 [gamma] = 0 in H_1(Mhat;Z).                       (4)

In particular the core class vanishes with coefficients in any odd-characteristic field. We do not need to decide whether it is nonzero integrally. Its mod-two dual is nonzero, because the orientation character w_1 of Mhat is nonzero and restricts to zero on the orientable N; by §3 this forces PD(w_1)=[gamma] over F_2.

## 6. Exclude every additional odd factor of the rotation order

In the mixed family gauge by a majority-sign piece motion. The linear group is dihedral: a rotation r with multiplier lambda of finite order n and a reflection s, with s r s=r^{-1}. Previously n was reduced to 12 modulo 24 (FOLLOWUP-06). Write n=12d with d odd.

Suppose d>1 and choose an odd prime p dividing d. Let k=F_p. On H let epsilon(g)=det(g), and define a crossed homomorphism with values in the 1-dimensional sign module k_epsilon by

    eta(r^j s^e) = j mod p,   e=0,1.

This is well-defined since p|n. The multiplication law of the dihedral group gives eta(gh)=eta(g)+epsilon(g)eta(h). Pull back along the graph representation to obtain a degree-one class on Theta with the associated sign local coefficients. It is nonzero: eta(r)=1, whereas every coboundary has value zero on a determinant-positive loop. Its pullback alpha on Mhat is nonzero by the same argument, using surjectivity on fundamental groups to lift the loop with image r. The coefficient system on Mhat is exactly O_k by the orientation-character identification. This use of crossed homomorphisms is equivalent to the usual degree-one cohomology with local coefficients: choose a base fiber, integrate edge cocycles on based loops, and changing the base potential adds (epsilon(g)-1)v.

Every exterior band transport preserves orientation and is a rotation through an integral multiple of pi/6 after alignment. Its multiplier belongs to the subgroup of twelfth roots in the cyclic group of order n; its exponent j is divisible by d=n/12. Hence all closed paths in N's spine have eta=0. Thus alpha restricts to zero on N, where the orientation system is trivial.

But (3) and (4) give a ZERO kernel for this restriction with coefficients O_k: the only possible dual image comes from the annulus core, which vanishes in ordinary H_1(Mhat;k) for odd p. This contradicts alpha!=0.

Therefore d has no odd prime divisor. Since d was already odd, we have proved

    n = 12.                                             (5)

No assumption of algebraicity of translation parts, or positivity under Galois conjugation, occurs in this argument.

## 7. Both puncture holonomies are half-turns

The two nonidentity rotations were of order 2 or 4. We can rule out order 4 for every n=12d with d odd, including (5).

The rotation-exponent parity

    beta(r^j s^e)=j mod 2

is an ordinary homomorphism H -> F_2, because n is even and negation is the identity in F_2. Its graph pullback is a class on Mhat. The determinant class is another graph pullback and equals w_1. The cup product beta cup w_1 is zero, by factorization through Theta.

By §5 and mod-two duality, PD(w_1)=[gamma]. Consequently beta evaluates to zero on gamma. A rotation of order 4 has exponent n/4 or 3n/4, which is odd for n=12d with d odd. Such a rotation cannot be the holonomy along gamma. The nonidentity option is therefore only the half-turn, with exponent n/2.

Thus both exceptional endpoint classes have holonomy -I. See the companion FOLLOWUP-07-ENDPOINTS.md for the additional direct constraints on their physical exterior vertices.

## 8. Why the inverse-holonomy local-system argument needs an additional step

The exterior gluing torus Sigma can be punctured at the two exceptional vertices. Its rotation local system is then well-defined. Each puncture has monodromy -I in the remaining case. These inverse monodromies do not mean the system extends over either individual vertex. For example, its fundamental group is free of rank three, and a nontrivial complex rank-one rotation representation on that group has H^1 of complex dimension two (a graph with one vertex and three loops gives three edge cochains and a rank-one coboundary). In contrast, the nontrivial local system on the unpunctured torus has zero first cohomology, which was the previous potential argument.

There is an exact affine relation for the punctured torus, useful when tracking endpoint centers. Choose standard based generators A,B for the handles and C1,C2 for the puncture circles, with relation [A,B] C1 C2=1 (choose compatible base paths). For the actual exterior affine transport representation, write the two handle motions as A(z)=alpha z+x, B(z)=beta z+y, and the two puncture half-turns as C1(z)=2p-z, C2(z)=2q-z in the common base frame. Then

    (1-beta)x + (alpha-1)y + 2(p-q) = 0.                 (6)

Indeed the commutator of the two preserving affine maps has the displayed first two terms as its translation; the product of the two half-turns has translation 2(p-q). This formula is unchanged after a coordinatewise projection linear over the real cyclotomic field of the exterior matrices. It does not by itself force p=q or force a common fixed point of all four maps. The complementary-annulus argument supplies a different way to use the fact that the two punctures are connected: it extends the relevant graph cohomology across the actual annulus in Mhat, with the correct orientation system, rather than incorrectly filling the singularities of Sigma independently.

## 9. Status

The only affine family still requiring exclusion is the mixed-sign relative group of rotation order exactly 12, with the prior quadratic extension/glide restrictions, all exterior transports preserving, and two half-turn singularities. The no-singleton and two-added-singleton subcases are excluded in the companion file. We have not proved the remaining family impossible in full. No new finite checker run, Lean implementation, kernel checking or literature priority investigation was performed. The new paper arguments use standard (including orientation-twisted) compact-surface duality; they have not been formalized.
