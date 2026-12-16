# Shortest generic direct return is 22 edges; bad-component circuit girth

**Paper proof, with an exact symbolic replay of sharpness.** This concerns actual finite affine returns in the generic all-direct lane. It does not exclude globally branching triple-bad routes or assert any full-contact component is clean. The “clean full-block” hypothesis is vacuous for a true three-core cover: [R14's finite contact ledger](../round-14/finite_contact_ledger.md) says that in the all-pair case every full pair block meets the triple locus, and in the missing-pair case every core meets the rim and every full pair block reaches it. The useful girth conclusion below concerns actual bad components and separated macro windows, not those full blocks.

## 1. Algebraic encoding

Normalize a generic all-direct triple to
\[
 f_0=1,\qquad f_1(z)=u z,\qquad f_2(z)=v z+t,\qquad t\ne0 ,
\]
where \(u,v\) are unit complex numbers. Assume they are algebraically independent over \(\mathbb Q\). This holds on a residual full-measure angle set (the restrictions of distinct Laurent monomials to the torus are independent Fourier modes, and the zero set of any nonzero trigonometric polynomial is nowhere dense and null). For a finite list of actual words one can instead check its actual finite-order possibilities directly.

A cyclic nonbacktracking geometric edge return has even length, alternate signs \(+,-,+,-,\ldots\), and different neighboring labels including across the wrap. A prefix map is \(u^m v^n(z+tA)\) for a Laurent polynomial \(A\). A label-1 step changes \(m\) by its sign and leaves \(A\) unchanged; a label-2 positive step from \((m,n)\) to \((m,n+1)\) adds \(u^{-m}v^{-(n+1)}\), and a negative step subtracts the monomial indexed by the upper endpoint of that vertical edge. Label 0 does not change the prefix map. Thus the identity predicate is exactly: endpoint \((0,0)\) and zero net signed count on every vertical lattice edge. Independence also makes every finite-order actual direct return the identity, since \(u^m v^n\) can be a root of unity only at \((m,n)=(0,0)\), and a finite-order translation is trivial.

Delete the label-0 steps to obtain the lattice walk on the two generators. This walk is still cyclically nonbacktracking: successive nonzero steps are either adjacent original entries, whose labels differ, or have one 0 between them and therefore the **same** sign. Two consecutive 0's were prohibited. If the identity predicate holds, the closed lattice 1-chain has zero vertical edge coefficients; on each row its horizontal coefficients make a finite 1-chain with zero boundary, hence they also vanish. So every traversed (undirected) lattice edge is used in each direction.

## 2. Paper lower bound 22 and explicit word

The connected support graph of a nonempty reduced, cyclic, neutral lattice walk has cycle rank at least 2. It has no degree-one vertex by cyclic nonbacktracking. A finite connected graph of minimum degree two and cycle rank at most one is a simple circuit; a reduced walk there stays in one orientation and cannot be neutral. To obtain rank at least two requires at least three distinct vertical edges: delete all vertical edges, leaving a forest of horizontal paths, and the first vertical edge connects different row components, so at least two additional edges are needed to create two cycles. The analogous argument gives at least three distinct horizontal edges. Each is traversed at least twice. Thus each of labels 1 and 2 is used at least six times.

Normalize any label as identity instead. On the pair of scalar linear generators this changes variables by invertible Laurent monomials (a unimodular exponent substitution), so independence persists, and the two new rotations cannot have a common center since all the original relative maps have no common fixed point. Thus **each of the three labels is used at least six times**. Counts are even: the two nonidentity exponent sums vanish and the total length is even. If the total were at most 20, choose a maximally frequent label as identity. The other two then would each be used exactly six times, so the support graph would have at most six (undirected) edges. This is impossible for a bipartite square-grid graph with minimum degree two and cycle rank at least two. Such a graph would have at most five vertices; on at most four vertices a simple bipartite graph has at most four edges, too few for rank two. With five vertices it needs six edges and hence would be \(K_{2,3}\), but in the square grid two vertices have at most two common neighbors.

Hence the shortest identity word is at least 22. The exact [symbolic word checker](short_universal_return_words.js) verifies sharpness by the word, in labels \(0,1,2\),

    [0,1,0,1,2,0,1,2,1,0,2,1,0,1,0,2,1,0,2,0,1,2].

The checker roots at label 0 and starts positive (cyclic rerooting and, if needed, reversing the word permits this). Through length 20 it finds zero rooted identities; at length 22 it finds 22 rooted identities. The paper lower bound is independent of this finite enumeration; the displayed word's edge cancellation alone witnesses sharpness. This universal relation need not be a geometrically feasible word in any specific polygon geometry.

## 3. Girth of the actual bad-component graph

Assume the three closed bad loci have **no triple bad contact in either placement**, the setting of D7's periodic partner theorem. In one placement, the two bad pair intersections partition each \(B_i\) into disjoint compact clopen pieces. Their continuum components consequently are exactly the relevant components of \(B_i\), shared pairwise among two labels. Use each such pair component as a port. For an incident label \(i\), \(f_i\) maps it onto a target port component: it is a component of \(B_i\), so its image is a component of the transported tag, and belongs to one clopen pair family. Thus the port graph is a bipartite multigraph of degree two, with actual isometries on its labeled edges. D7's actual periodicity implies each traversal is a finite component circuit (apply it to one point and then to its tag/component). A circuit may have a singleton or nondegenerate port; its return isometry preserves the whole port.

If the port is nondegenerate, translation/glide escape and circle-free irrational rotation rule out every infinite-order return isometry. Under the generic direct assumptions, its return must therefore be identity. By §§1–2 the circuit has at least 22 distinct edge steps (at least 11 distinct ports in each placement), using each label at least six times. An edge of the circuit with label \(i\) counts one distinct continuum component of \(B_i\). Since a nonempty bad locus has a nondegenerate continuum by the R02/D7 boundary-bumping argument, a hypothetical all-three-wild triple-bad-free witness in this generic lane must obey all of:

- each of the three \(B_i\)'s has at least six **connected components**;
- there are at least eleven bad pair components in each placement, and some bad pair has at least four components;
- in each placement some full pair block contains multiple bad pair components, since R14 bounds the *full* pair blocks by six.

These are genuine minimum-fragmentation constraints, not an inference of contradiction from the full-block bound. For example if any \(B_i\) has at most five connected components, an actual triple bad point is necessary in at least one placement. In a finitely guarded macro trap, the same word lower bound prunes any actual cyclic itinerary of total edge length at most 20 whose bad subset is locally nondegenerate; a candidate fixed center on an untested gate boundary is not automatically deleted.

## 4. A missing bad pair is excluded by a weaker angular criterion

Suppose one bad pair \(i,j\) is absent in one placement. D7's ONE-SIDE-SEPARATION makes it absent in both. Thus there is no triple bad point anywhere, and every nonbacktracking bad word alternates between the central label \(k\) and a leaf \(i\) or \(j\). Normalize label \(k\) to identity, the other linear factors to \(u,v\). In every cyclic return all occurrences of the two leaves have the same direction sign, since they have the same parity in the word. Hence its angular factor is \(u^a v^b\) or its inverse, with \(a,b\ge0\) not both zero. If no such nonnegative product is a root of unity, this contradicts D7's finite-order return on a nondegenerate bad class. Therefore **every bad pair meets in each placement** under this angular hypothesis, even without full algebraic independence. A sufficient special case is that both leaf angles are positive rational multiples of the same irrational angle after choosing numerical lifts, with the same sign. This argument makes no claim if the two lifted angles can exactly cancel.

No numerical search over pieces, no affine-line matching premise, and no Lean formalization enter these results.

The independent executable [replay log](short_return_replay.log) confirms zero identity words at lengths 2 through 20 and the first 22 rooted identities at length 22. The paper lower bound does not depend on the enumeration.
