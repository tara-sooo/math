# Every omitted label has an outer contribution, for all pairs of motions

**Theorem.** Consider the original problem with distinct equal-area regular hosts and three regularized labels. Fix any two of the three motions. The third closed label meets a genuine host rim in at least one placement. The conclusions below locate the contact and give a quantitative bound for that particular choice of omitted label. They apply simultaneously for the three choices, with the same measures on the labels. No orientation, arithmetic or frontier hypothesis is imposed.

This strengthens the [outer-annulus restriction](../round-29/rotation_pivot_outer_annulus.md) by keeping the individual extremal incidences, using exact disks in the vertex case and treating every relative isometry. It uses [the new triangle–hexagon exclusion](interior.md) only to eliminate one angle equality. The general theorem is a necessary condition. It does not exclude every placement.

## Normalization and the cut

Apply the inverse of the first chosen motion to the entire target. Call the hosts $S,T$, with $n,m$ sides respectively, and the three maps $1,g,h$, where $h$ is omitted. Use a single core-supported area allocation from [Round 8](../ROUND-08.md) before making any of the three coordinate changes. Denote its measures on the omitted source and target labels by $\mu,\nu$. They are dominated by area and supported on the respective closed labels. The proof works just as well for fractional allocations on the geometric masks, with the support of the allocation in place of a physical label. Using ordinary areas of overlapping closed pieces in the subtraction below would not be justified.

For Borel subsets $P\subset S$, $Q\subset T$ such that **both** retained maps $f=1,g$ satisfy
\[
   x\in S,\ f x\in T\quad\Longrightarrow\quad
                   (x\in P\ \Longleftrightarrow\ f x\in Q),
\]
we have
\[
                       \mu(P)-\nu(Q)=|P|-|Q|.                 \tag{1}
\]
Indeed the two retained terms cancel separately by pushforward. The argument is unchanged if membership equivalence fails on area-null sets.

Use one of the following functions $r$.

* For a relative motion with a fixed point $o$ use $r(x)=|x-o|$, for **any** such point, including on a reflection axis.
* For a nonzero translation use either linear unit coordinate perpendicular to the translation.
* For a glide reflection without a fixed point use unsigned distance to its axis.

These cases are exhaustive and $r(gx)=r(x)$. Let $M$ be the maximum over **both** hosts. Form the two tagged sets of maximizers; one can be empty. For a fixed point all maximizers are vertices. For the last two choices they are vertices or full supporting sides, with at most two supporting lines in each host.

## The vertex case

Suppose the union of the maximizing sets is finite. Make a bipartite graph on these tagged vertices, joining a source vertex to its image by each retained motion when that image is in the target. Include isolated vertices. For **each** connected component let $a,b$ be its two counts and put
\[
       D=a\theta_n-b\theta_m,\qquad \theta_k=\pi(1-2/k).
\]
For all sufficiently small $\epsilon>0$ the two unions $P,Q$ of host portions of open $\epsilon$-disks around the component vertices satisfy
\[
                           \mu(P)-\nu(Q)=D\epsilon^2/2.       \tag{2}
\]
In fact an image of a maximizing center outside the other closed host has positive clearance. Otherwise the image is a maximizing center in this very component. Use both directions, disjoint disks within each tag, and radii small enough to see only the vertex sectors. This proves the hypothesis of (1) and the exact formula. No analytic continuation of a circular profile is needed.

**Every such $D$ is nonzero.** The case with a zero count is immediate. Interchange hosts if necessary so $n<m$. If $D=0$ then $a>b$. If $a\le2$ we have $a=2,b=1$, which forces $(n,m)=(3,6)$, already excluded. If $a\ge3$, the only possibility is a Euclidean distance maximum about the center of the $n$-gon. The $m$-gon cannot also be centered there at the same radius, since the two areas at fixed circumradius increase strictly with the count, by strict decrease of $\sin t/t$ on $(0,\pi)$. So there are at most two maximizing vertices on the $m$-gon, adjacent if there are two, by maximizing a nonconstant linear functional on its vertex star. But each retained map can realize at most one incidence. Indeed two different $n$-gon vertices are separated by at least its side length, strictly larger than the $m$-gon side length. This strict comparison follows from $s_k^2=4\,\mathrm{area}\,\tan(\pi/k)/k$. Two edges cannot connect $a+b\ge4$ vertices. This also handles the centered triangle versus two square corners, where the *total* angle test alone can vanish.

In particular the sign dictates a tag in which the omitted label meets at least one of these very vertices. For example when $D>0$, at least one of its $a$ source vertices has upper disk density of $\mu$ at least $D/(2\pi a)$ by (2) and a finite pigeonhole argument. This implies closed contact at that vertex but need not give an exclusive sector. For a source singleton with no incident edge the entire small sector is forced.

## Supporting edges

If a full edge maximizes, let $u,v$ count the maximizing edges in the two tags. In the strips $P=S\cap\{r>M-\epsilon\}$ and $Q=T\cap\{r>M-\epsilon\}$, (1) yields
\[
                \mu(P)-\nu(Q)=(u s_n-v s_m)\epsilon+O(\epsilon^2).
\]
For a straight supporting edge the parallel slice at depth $t$ has length $s_k+O(t)$, while at a vertex it is $O(t)$. Opposite strips are disjoint for small $\epsilon$. The coefficient is nonzero by [irrationality of the equal-area side ratio](../round-34/all_counts_transcendental_rim_flux.md#1-separation-of-the-two-integral-side-masses). If just one edge occurs in each tag, strict monotonicity of the lengths suffices.

In fact the favored tag has at least $|u s_n-v s_m|$ **length** of the omitted closed label on the maximizing edges. For a closed label, at a fixed longitudinal coordinate where the point on the supporting line is absent, the inward point at sufficiently small depth is also absent. Integrating the indicators over a bounded interval of longitudinal coordinates and over normalized depth in $(0,1)$ gives the upper bound on the strip-area limsup divided by $\epsilon$ by reverse Fatou. Apply domination of the allocation by area. Isolated maximizing vertices have zero length in this argument. The [closed rim incidence ledger](../round-14/finite_contact_ledger.md) then gives a nondegenerate interval of contact.

## Simultaneous use

The same measures work for all three omitted labels. Choose any collection of the tests above, with disjoint chosen regions **for each fixed label in the same tag**. Pull everything back to the original source coordinates by the actual motion of each omitted label, including tests favorable to the target. For a union-area inequality, require disjointness for each fixed label **after** this pullback as well, or take only one test for that label. Each positive lower bound from (1) must be paid inside the pulled-back region intersected with that label's geometric mask. The sum of the demands is at most the area of the union of these intersections since the three label measures sum to area. With one group of small disks for each of the three labels, divide by $\epsilon^2$ and take the limit. Contributions at distinct centers separate, and at a common center the exact capacity is the area of the union of the clipped unit sectors, using the tangent cones of the masks. This gives a finite test with the nonzero coefficients in (2), including when the two outer radii agree.
