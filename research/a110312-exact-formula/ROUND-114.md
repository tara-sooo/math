# 第114報　Both full-size R94 root inventories fit the actual square

For all sufficiently large $h$, take $N=2^h-1$, $m=N-1$, $n=8N-3=8m+5$, $u=\pi/n,d=2\sin u$, circumradius one. The two R94 lenses have the full allowed size $s=2m+1=2N-1$, not the eight short roots of R73. There are binary dissections of these two lenses and an explicit joint arrangement of **all $2m$ main pieces** in a translated square of side $7/4$, by rigid motions without recutting them. Thus they fit strictly within the actual target square, whose side tends to $\sqrt\pi>7/4$. The assembled region is one Jordan disk. This is a strict packing of all specified main pieces, **not** a square dissection; it does not place the bow(s) or the 3–4 remaining pieces.

## 1. Ordering two roots

Measure each child of a binary split by its leaf count $l$ (it corresponds to the R73 arc of $2l-1$ sides). Write $(p,r)$ for a piece with child leaf counts $p,r$, interchangeable by mirror. For any one-root inventory one chooses orientations of its unordered pairs and forms a bipartite multigraph between vertices $\mathsf L_p$ and $\mathsf R_r$. If its nontrivial part is connected, replace every edge by two directed arcs, one each way. An Euler circuit orders the pieces in two identical roots as $(p_i,r_i)$ in the first and $(p_i,r_{i+1})$ in the second (read consecutive traversals $\mathsf R_{r_i}\to\mathsf L_{p_i}\to\mathsf R_{r_{i+1}}$). Thus alternate inventories really exist. Stacking by R73 §1 gives exactly one common boundary path and disjoint interiors. We give an ordering sufficient to check both dimensions, not just the existence of the circuit.

Let $A_j=2^j-1$. A distinguished node of level $k\ge2$ (size $A_k$) consists of a top $(A_{k-1},A_{k-1}+1)$, a child $(A_{k-1},1)$, and two children of size $A_{k-1}$ to recurse on: one distinguished, the other ordinary with offset 0. The offset of an ordinary node at level $k$ means size $A_k+d_0$, $d_0\ge0$. Split it as $(A_{k-1},A_{k-1}+d_0+1)$ and recurse on two ordinary children of offsets 0 and $d_0+1$. At level 1 the distinguished leaf has size 1; an ordinary node of size $1+d_0$ ends with the comb $(k,1)$, $1\le k\le d_0$. Root size is $A_h$.

For each $j\ge1$ put all pairs whose parent level is $j+1$ in group $j$. First list the unique buffer $(A_j,1)$, then all ordinary pairs $(A_j,A_j+d_0+1)$ including the top pair of the distinguished node (set $d_0=0$ there). Their order inside the group is immaterial in the limit. Group 0 consists of all bottom comb pairs $(k,1)$. All groups begin with right value 1; shifting the right list once leaves each $j\ge1$ inventory intact since the left label is constant, and leaves group 0 intact as its right labels are 1. This also describes an Euler tour explicitly. The two column inventories each have exactly $N-1$ pieces.

In columns based on horizontal edges of length $d$, define
$$
a(l)=\sin((4l-1)u)-\sin u,\qquad b(l)=\cos u-\cos((4l-1)u).
$$
These are the rightwards/upwards displacements of the block with $2l-1$ sides. For a first-column base $(x,y)$ in position $i$, the second-column base is $(x+d+a(r_i),y+b(r_i))$. The next first base is $(x+a(r_i)-a(p_i),y+b(r_i)+b(p_i))$. These coordinates give the R73 common interface directly; each column is a disk by monotonicity, and the intersection of columns is exactly the common boundary path.

For $h\ge7$ use the cyclic order
$$
\text{tail of 0};\quad 4,5,\dots,h-3;\quad 1;\quad h-1;\quad 3,2;\quad h-2;\quad\text{head of 0}.
$$
Split the bottom comb list 0 nearest to half its total horizontal drift. It is monotone, and the maximum absolute drift of one of its pieces is $O(h/2^h)$, so the choice of an endpoint tie is irrelevant. The square axes make angles $\pi/6,2\pi/3$ with those used for the columns.

## 2. Limiting support computation

At level $k$ there are $P_k=2^{h-k}$ nominal nodes, one distinguished. Treat its offset as zero. The sums over offsets satisfy
$$
S_k=\sum d_0=P_k-1-(h-k),\qquad
\sum_{\text{level }1}d_0(d_0-1)/2=2^{h-1}-1-h(h-1)/2.
$$
Indeed $S_k=S_{k+1}+P_{k+1}-1$, and the second factorial-moment recurrence adds $S_{k+1}$ each time. For fixed $j\ge1$, every within-group width is $O((2^j+h)/n)$ and the total group height tends to zero. The buffer displacement vanishes and the ordinary horizontal drifts are nonnegative with sum
$4u(2P_{j+1}-1-(h-j-1))+o(1)\to\pi/2^{j+1}$
by Taylor's formula (offsets are at most $h$). Thus its support envelope converges to a horizontal interval of that length. Group 0 converges to a horizontal interval **leftward** by $\pi/4$, since its drift is $-4u\sum d_0(d_0-1)/2+o(1)$ and its height vanishes. The tail/head each supply $-\pi/8$.

For fixed upper depth $\ell=h-j-1$, set $M=2^\ell$, $\theta_\ell=\pi/(4M)$, $a_\ell=\sin\theta_\ell$, $b_\ell=1-\cos\theta_\ell$. The group has one buffer and $M$ ordinary pairs. All $d_0\le\ell$; both child blocks of each ordinary piece have angular span tending to $\theta_\ell$. From a base $(0,0)$ the limit of an upward right block is
$$
\Gamma_\ell(t)=(\sin\theta_\ell-\sin t,\ \cos t-\cos\theta_\ell),\quad 0\le t\le\theta_\ell .
$$
A left block has the negative first coordinate. These follow either from the formula for the partial sums or uniform convergence of the polygonal interpolants. Write $K_\ell$ for the region bounded by the left block then the right, and right block then the left (these run from the origin to $(0,2b_\ell)$). The limiting group consists of the $M$ right-center instances based at $(0,2kb_\ell)$ and $M$ left-center instances based at $(-a_\ell,(2k+1)b_\ell)$, $0\le k<M$. The two vanishing-width buffers lie on the boundaries of the first and last instance. Its final displacement is
$$
  (-a_\ell,(2M+1)b_\ell).
$$
The set rather than just the area is bounded in the calculation.

Middle indices may be truncated uniformly. For $J\le j\le h-1-K$, ordinary total horizontal drift is bounded by $4u\sum_j(2P_{j+1})=O(2^{-J})$, since $a$ is increasing on the arguments in question and is $4u$-Lipschitz there. The sum of the absolute buffer drifts is at most $4u\sum_j A_j=O(2^{-K})$. Heights are bounded by a constant times $\sum_j u^2(P_{j+1}+1)(2^j+h)^2=O(2^{-K})+o_h(1)$, by $1-\cos z\le z^2/2$. The maximum lateral excursion of one piece from its base there is $O(2^{-K})+o_h(1)$. The same estimates control the second set of bases. Therefore the coordinatewise projected extrema converge to those of the following limit in the displayed order:
1. horizontal steps $-\pi/8,+\pi/16$ (the second is the sum of fixed $j\ge4$);
2. upper groups $\ell=\dots,4,3,2$ in decreasing order;
3. horizontal $+\pi/4$, group $\ell=0$, horizontal $+3\pi/16$, group $\ell=1$, horizontal $-\pi/8$.

## 3. Rational certificate and strict margin

The accompanying standard-library script uses rational intervals to bound projections of this limit along $\pi/6,2\pi/3$. It includes groups through $\ell=11$, taking 32 subintervals of each unit-radius arc. For $\ell\ge12$, total absolute buffer drift is at most $\sum\theta_\ell=\pi/8192$ and total height is at most $\tfrac12\sum(2^{\ell+1}+1)\theta_\ell^2<0.00031$, with any individual lateral excursion at most $2\theta_{12}$ (plus at most $2b_{12}$ in height). These stages and accumulated shift change each extremal projection by less than $0.002$. The sagitta error of an arc between two sampled points is at most $(\pi/128)^2/8<0.00008$. Only the first/last instance of each vertical translate family needs to be sampled for the two support extrema. The rounded numerical descriptions of the finite interval enclosures are
$$
[-0.594,1.121]\quad\hbox{and}\quad[-0.001,1.727].
$$
The exact checks add $0.005$ to each full projected span (two extrema) and give both spans strictly below $7/4$. Also $(7/4)^2<\pi$. By the established convergence, for sufficiently large $h$ the two finite, actual polygonal columns have both widths strictly below $7/4$ and fit without touching the boundary after translation in the actual square. This is an infinite family of placements with all R94 main pieces retained exactly. It leaves the explicit disk complement in the target and the original residual in the source; a common 3–4-piece completion has not been proved.


独立監査：Euler在庫、全片接合・Jordan性、極限7/4幅高、Fraction証明器の独立再生承認済み。残部の穴を埋める分割は未達。