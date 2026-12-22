# Six physical arms for the equilateral triangle and square

**Three-core necessity, not the solution of the square case.** No assumption
of Jordan boundaries, local connectedness, negligible frontiers or
orientation-preserving motions is made. Two parts concern a single arbitrary
straight triangle; the third uses both placements.

Let $S=[v_1,v_2,v_3]$ and $A_i=\overline{U_i}$ be the three cores with
nonempty connected open interiors, disjoint in pairs and covering $S$ after
closure. Assume $v_i$ is exclusive to $A_i$, and each closed pair
$P_{ij}=A_i\cap A_j$ meets. Put $K=A_1\cap A_2\cap A_3$.
These hypotheses apply to the unit-area equilateral triangle versus the
unit square: one closed label cannot contain two distinct tips, which are
$L=2/3^{1/4}>\sqrt2$ apart; hence three nonempty tip lists are different
singletons. Nonempty closed pairs follow from the [missing-pair
theorem](../round-34/missing_pair_finite_components.md).
The source altitude is $3^{1/4}<\sqrt2$. An inverse unit square through a
source tip need *not* miss the opposite side.

## 1. Uninterrupted arms

For each $ij$ there is a switch $x_{ij}=x_{ji}\in P_{ij}\cap[v_i,v_j]$ with
\[
     [v_i,x_{ij}]\subset A_i,\qquad [v_j,x_{ij}]\subset A_j.       \tag{1}
\]
Their lengths satisfy $a_{ij}+a_{ji}=|v_i-v_j|$; their actual images are
closed straight arms of the corresponding target materials. In particular,
for the maximum ray lengths $b_{ij}$ from $f_i(v_i)$ in the image direction
$f_i(v_j)-f_i(v_i)$ inside the square, $b_{ij}+b_{ji}\ge L$ on all three
source sides. Exclusivity is **not** asserted on entire arms.

Proof. Suppose some $p\in[v_i,v_j]$ misses both $A_i,A_j$. It is exclusive
to the third label $k$ and admits a full local half-disk collar, as does the
true sector at its own exclusive tip $v_k$. Join $v_k,p$ by a proper simple
crosscut with interior in $U_k$ (join short inward stubs in the connected
open set and simplify). Its opposite sides contain $U_i,U_j$ separately,
since they are connected and contain the inward collars of the two
separated rim points $v_i,v_j$. Their closures cannot meet anywhere on the
crosscut, including its exclusive endpoints. This contradicts
$P_{ij}\ne\varnothing$. Thus $[v_i,v_j]\subset A_i\cup A_j$.
This first step also follows from the single exclusive arc in
[R14 §2](../round-14/finite_contact_ledger.md).

Orient that side from $v_i$ to $v_j$. There cannot be $p<q$ with
$p\in A_j\setminus A_i$ and $q\in A_i\setminus A_j$: make a proper
crosscut from $v_i$ to $q$ *avoiding $A_j$*. For this it suffices to
join $q$ by a segment into a point of $U_i$ in a small ball missing $A_j$;
then join to the $v_i$ collar through $U_i$ and simplify. We do **not**
assume $q$ is accessible within $U_i$. The closed connected $A_j$
would avoid this crosscut but meet opposite arcs at $p,v_j$, impossible.
All the $A_i\setminus A_j$ points thus precede all $A_j\setminus A_i$
points. Choose a switch between the supremum of the former and the
infimum of the latter. The two classes are relatively open on the side;
both contain the respective near-tip intervals. Closedness proves (1),
including if supremum and infimum coincide.

## 2. Exact opposite-side degeneracy and accessibility

For distinct $i,j,k$, putting $e_{jk}=[v_j,v_k]$, one has
\[
               A_i\cap e_{jk}\ne\varnothing
                  \quad\Longleftrightarrow\quad P_{jk}=K.          \tag{2}
\]
Indeed, given $p\in A_i\cap e_{jk}$, a $q\in P_{jk}\setminus A_i$ would
allow a proper crosscut $v_j$ to $v_k$ avoiding $A_i$. A small relative
disk about $q$ missing $A_i$ meets both $U_j,U_k$; join interior points of
these sets inside the interior-host part of the disk and extend through
the open materials to the exclusive tip collars, then simplify. This works
also for $q$ on the true rim. The crosscut separates $v_i,p$, impossible
for the connected $A_i$ missing the crosscut. Conversely (1) supplies a
point of $P_{jk}$ on $e_{jk}$.
   
In this case $A_i\cap\partial S$ has exactly two components, by the
[R14 §2 exact component formula](../round-14/finite_contact_ledger.md).
The first is an arc through $v_i$, with extremities on its two incident
sides; its other component lies entirely in the relative interior of
$e_{jk}$, since $A_i$ contains neither of the endpoints $v_j,v_k$.
In particular the opposite contact is a single closed interval or point,
and the entire $i$-trace on its incident sides is just the two uninterrupted
prefixes at its tip. If there is *no* opposite hit, then $P_{jk}\setminus A_i$
is nonempty by (2) and contains an interior-host point: for a rim witness,
its small half-disk missing $A_i$ meets both other open materials; if the
open interior-host half-disk contained no pair contact, it would be the
disjoint union of two nonempty relatively closed sets. R14 then gives just
one component of the $i$ rim trace, the closed arc about $v_i$. Thus in
*every* case the two incident traces are exactly closed full prefixes,
and the overlap of the end labels on any chosen side is exactly one
closed interval or point. If the opposite label also hits that side,
the entire overlap is triple by (2), so every possible switch on it
lies in all three masks under each of their corresponding maps.
For the square, any such opposite hit and the image of its source tip
are in diagonally opposite corner squares of side
$1-\sqrt{\sqrt3-1}<0.145$: their distance is at least the altitude
$3^{1/4}$ and each unit-square coordinate difference is at most one.
Only the far contact, not the tip, is intrinsically bad by §3.

If $p$ in that opposite trace admits access from $U_i$ by an arc with open
part in $U_i$, then $P_{jk}=K=\{p\}$. Now join that access to the $v_i$
collar within $U_i$ and trim to a proper crosscut. The other two interiors
are on opposite sides and their closures can meet on this crosscut only
at $p$. In particular, distinct opposite points cannot both be accessible
from $U_i$. No accessibility at a general closed point is used.

## 3. All opposite hits in a counterexample are bad for the hitting label

Use the intrinsic closed bad sets $B_i$ of the wild reduction. At a good
point of the frontier the local Jordan collar gives accessibility from
$U_i$. Then, in an actual pair of placements surviving the previously
proved exclusions,
\[
                          A_i\cap e_{jk}\ \subset B_i.              \tag{3}
\]
Suppose instead $p$ in that trace were good for $i$. Section 2 gives
$P_{jk}=\{p\}$. In a sufficiently small neighborhood, the frontiers
of both $A_j,A_k$ lie in the union of the true rim, the local Jordan
frontier of $A_i$, and $\{p\}$: every interior-host frontier point
shares another closed owner. This union is locally a finite embedded graph
at $p$. To check this without assuming transverse intersection, intersect
the closed Jordan subarc in a slightly larger chart with the straight
rim near $p$. Their common part there is just $A_i\cap\partial S$,
already a finite union of rim intervals/points. Choose compact subarcs
with $p$ interior and no other portions of either arc entering a smaller
neighborhood; subdivide at endpoints of the common intervals and isolated
intersection points. The result is a finite embedded graph (a common arc
is one edge). In a star neighborhood of $p$ each open complementary
sector is entirely inside or entirely outside each closed label $j,k$.
Regular closedness recovers each there from its open sectors. Thus the
two frontiers are locally subgraphs and are locally connected throughout
a neighborhood of $p$, so neither is closed-bad there.

This would leave $B_j\cap B_k$ empty throughout the triangle, hence
empty in the other tag by [Dense R7 §4, one-side separation](https://github.com/tara-sooo/math/blob/91d9add6b419c1b3191309f0b43db9cdee6657ad/research/regular-polygon-dissection-wild-dense/ROUND-07.md).
Both triple bad intersections would be empty, excluded by the
[R34 no-triple-bad normalization](../round-34/no_triple_bad_normalization.md).
This proves (3). In particular a forced *good* boundary patch of the
same material cannot supply an opposite source hit. This does not show
that an inaccessible bad opposite contact is impossible.

**Scope.** Equations (1)–(3) constrain a genuine regularized connected
three-core witness. The topology, in particular (1) in the square case,
cannot simply be imputed to an arbitrary fractional Hall allocation.
