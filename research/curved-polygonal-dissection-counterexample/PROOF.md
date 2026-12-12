# A strict gap between Jordan and polygonal dissection numbers

## Abstract

There exist equal-area simple orthogonal polygons whose minimum number of closed Jordan-disk dissection pieces is five, but whose minimum number of polygonal Jordan-disk pieces is between six and twenty-seven. Both minima allow independent arbitrary Euclidean isometries, including reflections. We construct two conjugate four-interval exchanges with an arithmetically restricted translation group, derive a five-piece Jordan dissection, and obstruct polygonal dissections with those translations by a rational tensor invariant. Fifteen square appendages then force the prescribed translations in every dissection with at most five pieces. The arithmetic construction, geometric forcing and finite polygonal upper bound are proved below; no classification of general Jordan dissections or regular-polygon dissections is used.

## 1. Statement and conventions

A closed Jordan disk is a planar set bounded by a Jordan curve, including its bounded interior. Equivalently, it is an embedded closed topological disk. A polygonal Jordan disk is such a disk with a finite polygonal boundary. A simple orthogonal polygon here means a closed polygonal Jordan disk with horizontal and vertical edges.

A $k$-piece dissection of $S$ to $T$ consists of closed Jordan disks $P_1,\ldots,P_k$ and Euclidean isometries $g_1,\ldots,g_k$ such that
$$
 S=\bigcup_{i=1}^kP_i,\qquad T=\bigcup_{i=1}^kg_i(P_i),
$$
with pairwise disjoint ambient interiors in each union. In particular all pieces are contained in the corresponding parent. Let $d_J(S,T)$ be the minimum such $k$, and $d_{\rm poly}(S,T)$ the minimum with polygonal Jordan disks; a nonexistent minimum may be read as infinity. No assumption about the area, length or differentiability of a general Jordan boundary is made.

**Theorem.** There exist equal-area simple orthogonal polygons $S,T$ such that
$$
 d_J(S,T)=5<d_{\rm poly}(S,T)\leq 27.
$$

The proof has four substantive ingredients: an arithmetic conjugacy lemma (Section 2), its Jordan realization (Section 3), a finite synchronization lemma (Section 4), and exact motion forcing by appendages (Section 5). Section 6 supplies the numerical upper bound and concludes the proof.

## 2. Arithmetic conjugacy of four-interval exchanges

For a positive column vector $l\in\mathbb R^4$, let $J_l$ be the exchange of the four consecutive half-open intervals of lengths $l_1,l_2,l_3,l_4$ in source order $1,2,3,4$ into target order $4,2,1,3$. Each branch is a translation, with displacement vector $\Omega l$, where
$$
 \Omega=\begin{pmatrix}
 0&1&0&1\\
 -1&0&0&1\\
 0&0&0&1\\
 -1&-1&-1&0
 \end{pmatrix}.
$$
In particular $\Omega$ is skew-symmetric and $\det\Omega=1$.

**Lemma 1 (arithmetic conjugacy).** There exist positive vectors $w,b\in\mathbb R^4$ of coordinate sum one and an increasing homeomorphism $h:[0,1]\to[0,1]$ with the following properties:
1. $h$ maps the four source intervals for $J_w$ onto their corresponding intervals for $J_b$ and conjugates $J_w$ to $J_b$ on $[0,1)$.
2. Each of the two lists of four coordinates is linearly independent over $\mathbb Q$.
3. If $q,q'\in\mathbb Q^4$ are linearly independent, then
$$
 (q^{\mathsf T}w)(q'^{\mathsf T}b)-(q'^{\mathsf T}w)(q^{\mathsf T}b)\ne0.
 \tag{1}
$$
4. $w^{\mathsf T}\Omega b=0$.

### 2.1. A finite first-return calculation

For integers $m,n\geq2$ put
$$
 A(m,n)=\begin{pmatrix}
 0&0&1&1\\
 m-1&m&0&0\\
 n&n&n-1&n\\
 1&1&1&1
 \end{pmatrix}.
 \tag{2}
$$
These are the Keane-type matrices. We establish the exact induction needed here rather than invoking an existence theorem for a generic non-uniquely ergodic exchange.

Let $u$ be any positive vector, $U=\sum_j u_j$, $p=u_1+u_2$, and $l=A(m,n)u$. Thus
$$
 l_1=u_3+u_4,\quad l_2=(m-1)p+u_2,\quad
 l_3=nU-u_3,\quad l_4=U.
$$
The first return of $J_l$ to its fourth source interval, written in the coordinate $z$ measured from that interval's left endpoint, is as follows. Work on the open branch intervals first. The initial visit to interval 4 sends $z$ to the point $z$ in the original global coordinate. The translations on labels 1, 2 and 3 are respectively $U+l_2$, $p$, and $U$.

If $0<z<l_1$, the next visit is to interval 1, and then to interval 3 at offset $z+p$ from its left endpoint. Repeatedly adding $U$ gives the first entry into interval 4 after $n$ visits to interval 3 for $z<u_4$, or $n-1$ visits for $z>u_4$. If $z=l_1+r$, $0<r<p$, the next visit is to interval 2. Repeatedly adding $p$ gives $m$ visits to interval 2 for $r<u_2$ and $m-1$ for $r>u_2$. The first offset in interval 3 is respectively $r+u_1$ or $r-u_2$, and there are $n$ visits to interval 3 in both cases. These offsets lie strictly between the required interval boundaries until the indicated return, as follows from $l_3=nU-u_3$ and $u_j>0$.

The resulting table records the open branch, its label, the chronological itinerary before return (exponents denote repetition), and the returned coordinate in interval 4:
 
| Branch | Label | Itinerary | Returned coordinate |
|---|---:|---|---|
| $0<z<u_4$ | 4 | $4,1,3^n$ | $z+U-u_4$ |
| $u_4<z<l_1$ | 3 | $4,1,3^{n-1}$ | $z-u_4$ |
| $0<r<u_2$ | 2 | $4,2^m,3^n$ | $r+u_1+u_3$ |
| $u_2<r<p$ | 1 | $4,2^{m-1},3^n$ | $r-u_2+u_3$ |

The source order of the four branches in the $z$ coordinate is $4,3,2,1$, and the target order is $3,1,2,4$. Reversing the coordinate on the return interval gives source order $1,2,3,4$ and target order $4,2,1,3$, with length vector $u$. The visit-count columns of this return are exactly (2). Reversal is only a change of coordinate on an induced interval; no reversal is introduced in the original exchange.

We use open intervals in this calculation and in the tower argument below. All branch identities needed at endpoints will be obtained by continuity on each closed branch, not by identifying the right-continuous convention with its reversed version.

Direct multiplication also gives
$$
 \det A(m,n)=1,\qquad A(m,n)^{\mathsf T}\Omega A(m,n)=-\Omega.
 \tag{3}
$$
Every column sum is at least two. Any product of two such matrices is strictly positive: rows 3 and 4 of each matrix are positive, row 1 uses rows 3 and 4 of the next matrix, and row 2 uses its rows 1 and 2 with positive coefficients, whose combined support is all four columns.

### 2.2. Selecting a sequence of matrices with simultaneous avoidance

Write $f_j$ for the $j$th coordinate unit column, $P_0=I$, and
$$
 P_k=A(m_1,n_1)\cdots A(m_k,n_k),\qquad
 x_{k,j}=\frac{P_kf_j}{\lVert P_kf_j\rVert_1}.
$$
We track the ordered pair $(x_{k,3},x_{k,2})$, with the sum of the two $\ell^1$ distances as its metric. Our aim is to obtain limits $(w,b)$ that avoid every nonzero rational linear functional in either coordinate and every determinant in (1).

First we give finite certificates that the requisite avoidance polynomials are nonzero after *any* prefix $P$. Let $Q=A(m,n)A(m',n')$. The evaluated columns $Qf_2$ at the tuples
$$
 (2,2,2,2),\ (2,2,2,3),\ (2,2,3,2),\ (3,2,2,2)
$$
are $(3,4,8,5)^{\mathsf T},(4,4,9,6)^{\mathsf T},(3,6,10,6)^{\mathsf T},(3,6,8,5)^{\mathsf T}$. Their determinant as columns is $-2$. The evaluated columns $Qf_3$ at
$$
 (2,2,2,2),\ (2,2,2,3),\ (2,3,2,2),\ (3,2,2,2)
$$
are $(2,1,5,3)^{\mathsf T},(3,1,6,4)^{\mathsf T},(2,1,8,3)^{\mathsf T},(2,2,5,3)^{\mathsf T}$, with determinant $3$. Hence both sets of evaluated columns span $\mathbb Q^4$.

Use wedge coordinates in order $12,13,14,23,24,34$, so $v\wedge v'$ has coordinates $v_i v'_j-v_j v'_i$. By (3) every $Qf_2\wedge Qf_3$ lies in the hyperplane
$$
 H_0:\quad X_{12}+X_{14}+X_{24}+X_{34}=0,
$$
since $f_2^{\mathsf T}\Omega f_3=0$. The following five evaluations span that hyperplane:
 
| $(m,n,m',n')$ | $12$ | $13$ | $14$ | $23$ | $24$ | $34$ |
|---|---:|---:|---:|---:|---:|---:|
| $(2,2,2,2)$ | -5 | -1 | -1 | 12 | 7 | -1 |
| $(2,2,2,3)$ | -8 | -3 | -2 | 15 | 10 | 0 |
| $(2,2,3,2)$ | -9 | -5 | -3 | 20 | 12 | 0 |
| $(2,2,3,3)$ | -14 | -9 | -5 | 25 | 17 | 2 |
| $(2,3,2,2)$ | -5 | -2 | -1 | 19 | 7 | -1 |

The determinant of the first five coordinates of these five rows is $-6$. All entries and determinants in the certificates follow by multiplying the displayed integer matrices; no limiting parameter is involved.

For a fixed prefix $P$, invertible by (3), the polynomial $q^{\mathsf T}PQf_j$ is therefore nonzero for $q\in\mathbb Q^4\setminus\{0\}$ and $j=2,3$. For independent $q,q'\in\mathbb Q^4$, the polynomial
$$
 (q^{\mathsf T}PQf_3)(q'^{\mathsf T}PQf_2)
 -(q'^{\mathsf T}PQf_3)(q^{\mathsf T}PQf_2)
 \tag{4}
$$
is also nonzero. Otherwise the alternating form
$$
 (v,v')\longmapsto
 (q^{\mathsf T}Pv)(q'^{\mathsf T}Pv')
 -(q'^{\mathsf T}Pv)(q^{\mathsf T}Pv')
$$
would annihilate all the displayed wedges, hence the whole hyperplane $H_0$. It would be a multiple of the alternating form with matrix $\Omega$. But it is a nonzero form of rank two (the two functionals are independent), whereas every nonzero multiple of $\Omega$ has rank four. This is impossible. Interchanging $f_2,f_3$ only changes the sign. Normalization multiplies these evaluated linear forms and determinants by nonzero scalar factors.

Next we show that the parameters realizing nonvanishing can be chosen with arbitrarily small motion of both tracked normalized columns. For a fixed prefix with nonnegative columns $c_j=Pf_j$ of positive norm,
$$
 PA(m,n)f_3=c_1+(n-1)c_3+c_4,\qquad
 PA(m,n)f_2=mc_2+nc_3+c_4.
$$
As $n$ increases, the first normalized column tends to the old normalized third column. For each sufficiently large fixed $n$, as $m$ increases, the second tends to the old normalized second column. Thus for any tolerance $\delta>0$, every sufficiently large integer $n$ admits every sufficiently large integer $m$ with joint movement less than $\delta$. We can additionally require $n\geq10$, $n\geq 2m_{\rm previous}$ if there is a previous matrix, and $m\geq 3(n+1)$; none obstructs these successive choices. Repeat after the first new matrix, using a tolerance half as large at each of the two steps.

The resulting allowed four-tuples (for a fixed prefix and fixed positive budget for the two steps) cannot all be zeros of a nonzero polynomial. Indeed, for every sufficiently large first $n$, every sufficiently large first $m$ is allowed; for each such pair, every sufficiently large second $n'$ and then every sufficiently large second $m'$ is allowed. A polynomial vanishing at every such tuple must first be identically zero in $m'$ for the fixed preceding variables, then identically zero in $n'$, then in $m$, then in $n$, by the univariate finite-root property. This proves the required polynomial avoidance with an arbitrary positive movement budget, even with the additional growth inequalities. The small evaluation tuples used for the certificates need not themselves satisfy those inequalities.

Enumerate the countable family consisting of
- $q^{\mathsf T}w\ne0$ and $q^{\mathsf T}b\ne0$ for all nonzero integer $q$;
- (1) for all independent integer pairs $q,q'$.

Clearing denominators suffices for rational vectors. At stage $s\geq1$, append two matrices, using the preceding polynomial argument to make the $s$th condition nonzero at the normalized pair at the end of the stage. Require the sum of joint movements at the two steps to be less than
$$
 \delta_s=2^{-s-3}\min(1,\eta_1,\ldots,\eta_{s-1}),
 \tag{5}
$$
where the minimum at $s=1$ is 1. After stage $s$, choose a positive $\eta_s\leq1$ such that all the first $s$ conditions stay nonzero in the closed joint ball of radius $\eta_s$ about the current pair. Such a radius exists: inductively the previously imposed conditions are still nonzero, since for each earlier stage $i$ the sum of subsequent movements up to this stage is bounded by $\sum_{t>i}\delta_t<\eta_i$; the new condition was made nonzero by construction. Continuity of finitely many polynomials then gives the radius.

The sum of (5) over all $s$ is at most $1/8$. Consequently both normalized column sequences, including odd prefixes, converge. The limit pair $(w,b)$ remains distinct, since at the start the distance between $f_3$ and $f_2$ is 2 and the sum of their movements is at most $1/8$. For every stage $i$, the limiting pair has distance less than $\eta_i$ from the pair at that stage, so every enumerated condition holds at the limit. In particular no conclusion is inferred merely from nonvanishing at finite prefixes.

For any fixed $k$, both limits lie in the closed normalized cone generated by the columns of $P_k$: all later normalized columns lie there. Using the cone for $P_{k+2}$ and the strict positivity of its last two factors shows that $P_k^{-1}w$ and $P_k^{-1}b$ have all coordinates strictly positive, not just nonnegative. To see this, write either limit as $P_{k+2}u$ with $u\geq0$, $u\ne0$; multiplication by the positive two-factor matrix gives the claim. With $k=0$ this proves positivity of $w,b$; their coordinate sums are one by normalization. Finally
$$
 (P_kf_3)^{\mathsf T}\Omega(P_kf_2)
 =(-1)^k f_3^{\mathsf T}\Omega f_2=0
$$
by (3), so $w^{\mathsf T}\Omega b=0$ by passage to the limit. This completes the arithmetic part of Lemma 1.

### 2.3. Realizing both limits and constructing the conjugacy

We justify the full interval geometry of the nested induction, including why the same matrix sequence gives a compatible increasing conjugacy. Let $l$ denote either $w$ or $b$. Set $u^{(k)}=P_k^{-1}l>0$. The relation $u^{(k)}=A(m_{k+1},n_{k+1})u^{(k+1)}$ permits the exact first-return calculation of Section 2.1 at every stage.

At stage zero the base is the whole interval, the four base branches are its source intervals, and the return time is one. Inductively select the fourth source interval of the induced exchange as the next base, reversing the induced coordinate as above. Denote the physical base interval by $B_k(l)$ (we use its closure when discussing endpoints). The first-return towers over the four open branches in $B_k(l)$ consist of the successive original-exchange images of each branch up to, but not including, its return. Each floor is an open interval, mapped by a translation along its specified original itinerary. This follows by induction: the next induced itinerary is the one in the table, and each visit to a stage-$k$ branch is replaced by its entire stage-$k$ itinerary. An original return to the smaller base must first be a return to the larger base. Thus the new return times and visits are exactly obtained by concatenation, with no hidden intervening visits. Statements here concern branch interiors; the finitely many cut endpoints at any stage need not obey a reflected half-open convention.

The original visit-count matrix at stage $k$ is $P_k$ by multiplication of the visit counts in (2); the height of tower $j$ is consequently $H_{k,j}=\lVert P_kf_j\rVert_1$. All its floors have length $u^{(k)}_j$. The open floors of all towers are pairwise disjoint: if two forward images of base branches before their first returns meet, invertibility of the original exchange either identifies the base point and time or produces an intervening return to the base. More explicitly, if $J_l^a(x)=J_l^{a'}(x')$ with both $x,x'$ in base branches, and $a>a'$, then $J_l^{a-a'}(x)=x'$ in the base before its prescribed return, a contradiction; if $a=a'$ the branch interiors are disjoint. The sum of their lengths is
$$
 \sum_j H_{k,j}u^{(k)}_j
 =\mathbf 1^{\mathsf T}P_k u^{(k)}=\mathbf 1^{\mathsf T}l=1.
$$
Hence their closures cover $[0,1]$ and the intervals form a finite partition up to endpoints. Each finer tower floor lies in a previous tower floor, by the itinerary concatenation above. The stage-zero partition is included in this refinement. The base is itself the union of the four bottom floor closures.

Each stage has the same ordered labelled floors for both length systems. To prove this, fix a finite prefix of length $k$ and allow the terminal positive vector $u$ to vary, using $l=P_ku$ (or its normalization). The itinerary concatenation and the reversals of the coordinate are independent of $u$. Every floor endpoint is continuous in $u$; for unnormalized $l$ it is a linear combination of entries of $u$, obtained from interval endpoints by the fixed translations and coordinate reversals. All floor lengths stay positive and the floors are disjoint as just shown. The order of their midpoints cannot change on the connected positive cone (nor on its normalized section): a change would force coincident midpoints of two disjoint open floors. This proves the order assertion. Refinement inclusions, which are specified by concatenation of itineraries, also agree. In particular the correspondences between old endpoints remain unchanged at each refinement.

Since every column sum of $A$ is at least two, $\min_j H_{k,j}\geq 2^k$. Each floor has length at most $2^{-k}$, and
$$
 |B_k(l)|=\sum_j u^{(k)}_j\leq 2^{-k}.
$$
Let $h_k$ be the increasing piecewise affine homeomorphism that matches the ordered floor endpoints for $w$ to those for $b$. For any $k'\geq k$, $h_{k'}$ and $h_k$ agree on the stage-$k$ endpoints and send each stage-$k$ floor closure into the corresponding floor closure. Hence $\lVert h_{k'}-h_k\rVert_\infty\leq2^{-k}$. Their uniform limit $h$ is continuous and increasing in the weak sense. It is strictly increasing: for $x<y$, choose two distinct stage-$k$ endpoints strictly between them (possible by the mesh bound); their distinct ordered images are fixed by all later maps. Since $h(0)=0$ and $h(1)=1$, $h$ is a homeomorphism. It matches the original source cuts because the partitions refine stage zero.

Take $x$ outside the countable union of all stage floor endpoints for $w$. It lies in an open original branch, and $h_k(x)$ and $h(x)$ are in its corresponding open branch for $b$. For each $k$, if the floor of $x$ is not its tower's top floor, both exchanges send the corresponding floors to their respective next floors by translations. The affine floor maps therefore give $h_k(J_w x)=J_b(h_k(x))$ exactly. If it is a top floor, both $h_k(J_w x)$ and $J_b(h_k(x))$ are in $B_k(b)$: the first returns to the base for $w$ and $h_k$ maps the base onto the corresponding base. Their distance is at most $2^{-k}$. Passing to the limit, using continuity of $J_b$ within the branch containing $h(x)$, proves the conjugacy on this dense set.

In particular, writing $d=\Omega w$ and $e=\Omega b$, for every closed source interval $I_j=[s_{j-1},s_j]$, where $s_j=\sum_{a\leq j}w_a$, continuity of $h$ and density give the branch identity
$$
 h(x+d_j)=h(x)+e_j\qquad (x\in I_j).
 \tag{6}
$$
Here $x+d_j$ at a right endpoint is the endpoint of that branch's target interval, not the next branch's image. Taking the right-continuous branch at each cut proves the asserted conjugacy on $[0,1)$. This proves Lemma 1. $\square$

In measure language, Lebesgue probability on $[0,1)$ and its pushforward by $h^{-1}$ are two distinct invariant probabilities for $J_w$, since $J_b$ is Lebesgue preserving. They are nonatomic and of full support; their masses on the four source intervals are $w$ and $b$. We do not need either measure to be ergodic, or an additional minimality theorem.

## 3. The five-piece realization

Use Lemma 1, and write $d_0=e_0=0$, $v_j=(d_j,e_j)$ for $0\leq j\leq4$, and $Y(x)=1+h(x)$. Put
$$
 S_0=[0,1]\times[0,4],\qquad
 T_0=\bigcup_{j=1}^4 (I_j+d_j)\times[0,4+e_j].
 \tag{7}
$$
Here the four closed target intervals $I_j+d_j$ have disjoint interiors and cover $[0,1]$. Their order is $4,2,1,3$. All $|e_j|<1$ by positivity and normalization of $b$, so the heights are strictly between 3 and 5. The positive-height histogram is a simple orthogonal polygon: successive columns meet along the nondegenerate common portion of a vertical side, and the outer boundary is the bottom segment, two outer sides and the horizontal top steps joined by the vertical height changes (omit zero-length changes).

Define the five source disks
$$
 \begin{aligned}
 C_0&=\{(x,y):0\leq x\leq1,\ 0\leq y\leq Y(x)\},\\
 C_j&=\{(x,y):x\in I_j,\ Y(x)\leq y\leq4\},
       \qquad 1\leq j\leq4.
 \end{aligned}
$$
They are Jordan disks: a region over a closed interval between continuous lower and upper graphs with strictly positive gap is homeomorphic to a rectangle by affine interpolation in the vertical coordinate. The graph $Y$ is continuous and $1\leq Y\leq2$. The five disks cover $S_0$ exactly, with disjoint interiors. By (6), the translate $C_j+v_j$ is precisely the region over $I_j+d_j$ between $Y(x)$ and $4+e_j$. Thus $C_0$ and the four translated caps cover $T_0$ exactly, including all the closed vertical edges at cuts, with disjoint interiors. The equal area is obtained directly from the polygonal parents:
$$
 |T_0|=4+\sum_j w_je_j
      =4+w^{\mathsf T}\Omega b=4=|S_0|.
 \tag{8}
$$
In particular no assertion about the areas of boundaries of arbitrary Jordan witnesses enters (8).

Let $\Lambda=\sum_{j=1}^4\mathbb Z v_j$. Unimodularity of $\Omega$ gives
$$
 \Lambda=\{(q^{\mathsf T}w,q^{\mathsf T}b):q\in\mathbb Z^4\}.
 \tag{9}
$$
The map in (9) is injective since the coordinates of $w$ are rationally independent. We call a subgroup of $\mathbb R^2$ line-simple if its intersection with each one-dimensional real linear subspace is discrete in that subspace. By (1), preimages of elements on any one such line have rational span of dimension at most one. If nonzero, that span is a rational line generated by a primitive integer vector, and its intersection with $\mathbb Z^4$ is cyclic (the primitive vector has relatively prime coordinates). Its image, and hence the actual intersection with the real line, is discrete. This proves that $\Lambda$ is line-simple; no claim that it is discrete in the plane is needed.

Also the five horizontal displacements $d_0,\ldots,d_4$ are distinct, since the four rows of $\Omega$ and the zero row are distinct integer vectors and $w$ is rationally independent.

## 4. Tensor area and finite straight-edge synchronization

All tensor products below are over $\mathbb Q$. For a finite oriented polygonal boundary list $p_i=(x_i,y_i)$, with indices cyclic, put
$$
 F(p)=\frac12\sum_i(x_i\otimes y_{i+1}-x_{i+1}\otimes y_i)
       \quad\in\mathbb R\otimes_{\mathbb Q}\mathbb R.
 \tag{10}
$$
Translation leaves (10) unchanged: all terms added by the translating coordinates telescope. Reversing the orientation negates it. Inserting a subdivision point on a horizontal or vertical edge does not change (10), by bilinearity and the common coordinate. Inserting an oblique subdivision point is not claimed to preserve it.

For a simple orthogonal polygon $R$ write $D(R)=F(\partial R)$ with counterclockwise orientation; the axis-edge subdivision property makes this unambiguous. For a rectangle of width $a$ and height $b$ it is $a\otimes b$ by (10) and translation. It is additive for finite orthogonal polygon dissections without moving the pieces: split all edges at physical intersection endpoints and cancel each oppositely oriented internal edge segment. Only parent boundary segments remain, and subdivisions on them do not change (10).

**Lemma 2 (synchronization).** Suppose $S,T$ are simple orthogonal polygons and $P_i$, $P_i+t_i$ form an exact finite polygonal Jordan dissection with disjoint interiors in each placement. If all $t_i$ belong to a line-simple subgroup $\Gamma$ of $\mathbb R^2$, then $D(S)=D(T)$.

*Proof.* Use source coordinates for every intrinsic polygon edge of the $P_i$. Keep the finitely many closed edge segments, with their labels; collinear consecutive edges may be kept separately. Consider both physical placements. Take as finite seeds the coordinates of all intrinsic vertices, all vertices of the two parents, all isolated edge intersection points and endpoints of overlapping edge intervals in the two placements, considering parent edges as well as piece edges. For intersection points it suffices to take their physical coordinates: pulling back a target point by $t_i$ changes it only by an element of $\Gamma$. Let $Z$ be the union of the translates of all these seeds by $\Gamma$.

On every intrinsic oblique edge $L$ mark all points of $L\cap Z$. There are finitely many: for any one seed coset, two intersection points on $L$ differ by an element of $\Gamma$ on the real direction line of $L$. The intersection of $\Gamma$ with that line is a discrete subgroup, so a bounded segment meets the coset only finitely often. There are only finitely many seeds and edges. The marked points include the endpoints. These marks give a single intrinsic subdivision for every oblique edge, used in both placements.

If two physical oblique edges overlap along an interval, its endpoints are marked. Any mark of one edge lying on the other edge is a mark of the other as well: in the source both intrinsic coordinates coincide, and in the target their difference is $t_i-t_{i'}\in\Gamma$; $Z$ is invariant under these translations. Thus on an overlap the two subdivisions agree exactly, including all inserted points, rather than merely the original intersection endpoints. In each placement separately refine the horizontal and vertical edges wherever needed at physical intersections and overlaps, with no requirement to synchronize their subdivisions. The oblique edges already include all intersection seeds, so no further oblique subdivision is required.

For clarity, the finite cancellation used here follows from the local structure of polygonal Jordan disks. Away from the finitely many vertices and subdivision endpoints, each physical open edge segment has a neighborhood in which each incident polygon lies on precisely one side of that edge, and no other edge crosses it. At most one incident polygon occupies each side, by disjoint interiors; if the segment lies inside the parent, the cover forces a polygon on both sides. If it is on the parent boundary, precisely the interior side is occupied. Consequently the boundary lists of the pieces, all counterclockwise, cancel along each interior elementary segment in opposite directions and give the subdivided counterclockwise parent boundary along exterior segments. All exterior segments are axis-parallel. This argument also covers nonconvex polygonal pieces and contacts consisting of isolated points, which contribute no edge.

Evaluate (10) on each piece with the common oblique subdivisions. Its value in the two placements is the same by translation and invariance under the separately chosen axis subdivisions. Adding the values gives $D(S)$ and $D(T)$ respectively by the preceding segment cancellation. This proves the lemma. $\square$

For (7), orthogonal additivity gives
$$
 D(T_0)-D(S_0)=\sum_{j=1}^4 w_j\otimes e_j\ne0.
 \tag{11}
$$
Indeed the $w_j$ are rationally independent, so each coordinate functional on their rational span extends to a rational-linear functional on $\mathbb R$ (extend a vector-space basis). Applying the $j$th such functional to the first tensor factor of a zero sum would give $e_j=0$ for all $j$. But $e=\Omega b\ne0$. This is a genuine tensor obstruction, despite the ordinary real area difference being zero.

For any $\varepsilon>0$, apply $(x,y)\mapsto(x,\varepsilon y)$ to the two parents and the five disks of Section 3. Denote the scaled parents by $S_\varepsilon,T_\varepsilon$, and the scaled motions by
$$
 t_j=(d_j,\varepsilon e_j),\qquad 0\leq j\leq4.
$$
This nonsingular linear map preserves the Jordan-disk and covering properties; it conjugates translations to translations. Their group $\Lambda_\varepsilon$ is line-simple since inverse images of direction lines under the scaling are direction lines, with discreteness preserved. The ordinary area of each scaled parent is $4\varepsilon$, and
$$
 D(T_\varepsilon)-D(S_\varepsilon)
 =\sum_j w_j\otimes(\varepsilon e_j)\ne0.
 \tag{12}
$$
Multiplication by $\varepsilon$ on the second factor is an invertible $\mathbb Q$-linear map, justifying the last inequality. This scaling is performed before the marker construction; no claim that anisotropic scaling preserves arbitrary isometries is required.

## 5. Forcing the motions by fifteen square appendages

We now modify the scaled parents so that any witness with at most five pieces must use precisely $t_0,\ldots,t_4$ as its translations, regardless of its initially allowed rotations or reflections.

### 5.1. Choice of centers and strict margins

There are fifteen labels $\alpha=(i,a)$, where $0\leq i\leq4$ and $1\leq a\leq3$. Write $i(\alpha)$ for the group of a label. Choose source centers $p_\alpha=(X_\alpha,Y_\alpha)$ in the following open rectangles: for $i\geq1$, $X_\alpha\in\operatorname{int} I_i$ and $2<Y_\alpha<3$; for $i=0$, $0<X_\alpha<1$ and $-3<Y_\alpha<-2$. Put
$$
 q_\alpha^0=p_\alpha+(d_i,0),\qquad
 q_\alpha^\varepsilon=p_\alpha+t_i.
$$
The superscript zero is only a limiting center configuration, not a dissection.

Require these finite conditions:
 
(G1) The $X_\alpha$ are pairwise distinct, as are the $X_\alpha+d_{i(\alpha)}$. The three $p_\alpha$ in each group are noncollinear.

(G2) For distinct $\alpha,\beta$ and distinct $\gamma,\delta$, the equality
$$
 |p_\alpha-p_\beta|=|q_\gamma^0-q_\delta^0|
$$
is permitted only when $\{\alpha,\beta\}=\{\gamma,\delta\}$ and the two labels belong to the same group.

(G3) For every $\alpha$ in group $i$, every $j\ne i$, and every $\beta$ in group $l$,
$$
 X_\alpha+d_j\ne X_\beta+d_l,\qquad
 X_\alpha+d_i-d_j\ne X_\beta.
$$

All conditions can be satisfied simultaneously. Regard the thirty center coordinates as independent variables in the nonempty product of the indicated open rectangles. Each forbidden equality, using squared distances in (G2), defines the zero set of a nonzero real polynomial. For different unordered pairs in (G2), a variable of a label present in only one pair has a nonzero quadratic coefficient in the difference. For the same unordered pair in distinct groups the squared-distance difference has a nonzero linear coefficient because their $d_i$ are distinct. The equalities in (G3) involve independent variables when the labels differ; when the labels coincide, their difference is the nonzero constant $\pm(d_j-d_i)$. The polynomials for (G1) are also nonzero, by independence of the center variables (the noncollinearity determinant is not identically zero). A nonzero real polynomial cannot vanish on an open box, by induction on the number of variables and the univariate finite-root property. A finite union of such zero sets has empty interior, for example by taking the product of their nonzero defining polynomials. Fix centers in the complement.

In particular all required horizontal gaps and forbidden distance differences have a positive minimum over their respective finite sets. The distances of each center's $x$ coordinate from the endpoints of its required source and target strips are positive. These facts allow the strict small-scale choices below.

### 5.2. Nearness of an isometry matching a triple

Let $r>0$ and let $K_\alpha$ be the closed axis-parallel square of half-side $r$ centered at $p_\alpha$, with corresponding target square $K'_\alpha=K_\alpha+t_i$. Say that an isometry $g$ matches $\alpha$ to $\beta$ when $g(K_\alpha)\cap K'_\beta\ne\varnothing$.

If $g(x)=Ax+c$ matches each of the three labels in group $i$ to its corresponding target label, then
$$
 |g(p_{i,a})-(p_{i,a}+t_i)|\leq 2\sqrt2\,r,\qquad a=1,2,3.
 \tag{13}
$$
This follows by taking an intersection point and using the circumradius $\sqrt2\,r$ of each square. Subtract (13) for $a=1$ from those for $a=2,3$. The norm of $(A-I)(p_{i,a}-p_{i,1})$ is at most $4\sqrt2\,r$. Since those two fixed difference vectors form a basis, $\lVert A-I\rVert\leq Cr$ for some constant independent of $r,\varepsilon,g$ (operator norm). From (13) at $a=1$ and this norm bound we also get
$$
 |g(x)-(x+t_i)|\leq Cr,\qquad
 |g^{-1}(y)-(y-t_i)|\leq Cr
 \tag{14}
$$
on a fixed bounded region containing all source and target squares, for $0<r\leq1/4$ and $0\leq\varepsilon\leq1/10$. To get the second inequality apply the first at $y-t_i$ and use that $g$ is an isometry. Choose the bounded region for the first estimate large enough to include those points, and increase $C$ to work for all five triples. This uses no restriction on the orthogonal matrix $A$.

### 5.3. Positive sizes and the augmented Jordan witnesses

Choose $r>0$ sufficiently small, independently of $\varepsilon$, to satisfy all of the following:
- $r<1/4$, $(C+\sqrt2)r<1/4$, and $Cr<1/4$;
- all source horizontal footprints $[X_\alpha-r,X_\alpha+r]$ are disjoint, and all target horizontal footprints $[X_\alpha+d_i-r,X_\alpha+d_i+r]$ are disjoint; each lies strictly inside its required strip;
- the distances between distinct centers in each configuration at $\varepsilon=0$ exceed $8\sqrt2\,r$, and the forbidden distance differences in (G2) exceed $8\sqrt2\,r$ in absolute value;
- a horizontal interval of radius $(C+\sqrt2)r$ about the correct target center coordinate $X_\alpha+d_i$ misses every other target footprint, and the corresponding interval about $X_\alpha$ misses every other source footprint;
- for $j\ne i$, horizontal intervals of radius $(C+\sqrt2)r$ about $X_\alpha+d_j$ and $X_\alpha+d_i-d_j$ miss all target footprints and all source footprints, respectively.

These are finitely many strict inequalities with positive limiting gaps by (G1)–(G3); their existence follows by decreasing $r$. Next take $0<\varepsilon<1/10$ sufficiently small that the distinct-center distances in the target and the forbidden source/target distance differences still exceed $4\sqrt2\,r$ (continuity of the finite comparisons). In addition take $4\varepsilon<4r^2/10$. All horizontal conditions are independent of $\varepsilon$. The two base polygons lie in $0\leq y\leq5\varepsilon$. Every ball of radius $(C+\sqrt2)r$ centered at any of
$$
 p_\alpha+t_i,\quad p_\alpha,\quad
 p_\alpha+t_j,\quad p_\alpha+t_i-t_j
$$
lies outside this height range, since $|Y_\alpha|>2$, $|e_j|\leq1$, $2\varepsilon<1/5$, and the radius is less than $1/4$. These are exactly the neighborhoods needed for correct- and wrong-motion exclusions.

Let $a_0$ be a positive common stem half-width smaller than $r$. For a label of group $i\geq1$, attach a vertical closed rectangle centered horizontally at $X_\alpha$, from $y=4\varepsilon$ to $y=Y_\alpha-r$, of width $2a_0$. For group 0 attach the analogous rectangle from $y=Y_\alpha+r$ to $y=0$. Denote by $E_\alpha$ the union of that stem and its square, and by $E'_\alpha=E_\alpha+t_i$ the translated appendage. All stems have strictly positive length, bounded by 4, so take $a_0$ sufficiently small that their total area is less than $4r^2/10$.

The entire appendage lies in the horizontal footprint of its square. In the source it meets the base only in the width-$2a_0$ attachment segment on its original owner's top edge (or bottom edge for group 0). In the target it meets the base at the corresponding translated segment: for $i\geq1$ the segment lies on the top edge of the target cap of height $\varepsilon(4+e_i)$, at $x$ strictly inside its column; for group 0 the lower edge is unchanged. Distinct appendages are disjoint in each placement by their disjoint footprints.

We recall a simple gluing fact: two embedded closed disks meeting exactly in a nondegenerate proper closed boundary arc of each, and nowhere else, have union an embedded closed disk. Indeed parameterize each by a closed half-disk with the common diameter mapping homeomorphically onto the identified arc by the same parametrization. Such parameterizations exist by mapping their boundary circles first (a prescribed boundary homeomorphism of a disk extends radially after identifying it with the unit disk). The two maps glue to a continuous bijection from the closed unit disk to the union; compactness and the Hausdorff property make it a homeomorphism. Their other boundary arcs form the new Jordan boundary. In the polygonal situation the new boundary is polygonal, and orthogonal if the original boundaries were orthogonal. This also proves the fact when the joining arc is a proper subsegment of an edge.

In particular each square plus its positive-width stem is a simple orthogonal polygon by gluing. Define
$$
 S=S_\varepsilon\cup\bigcup_\alpha E_\alpha,\qquad
 T=T_\varepsilon\cup\bigcup_\alpha E'_\alpha.
 \tag{15}
$$
Repeated gluing along the disjoint attachment segments shows that both are simple orthogonal polygons. Similarly glue the three corresponding appendages to each scaled original owner of Section 3; the result is a Jordan disk. The five new disks are sent by $t_i$ to the five corresponding augmented target disks. Both covers are exact, as the added sets occur precisely in their indicated groups. Their interiors are disjoint: the constituent disks and appendages have disjoint interiors except for the same-owner gluing, and any open overlap of two augmented owners would contain a point away from all finitely many constituent boundaries (closed sets with nowhere dense boundaries), hence a point in two distinct constituent interiors. Thus $d_J(S,T)\leq5$.

The two parent areas agree because their polygonal bases have equal area and their appendages occur in translated pairs with intersections only along straight joining segments. Write $K=\bigcup_\alpha K_\alpha$, $K'=\bigcup_\alpha K'_\alpha$ and $M=4r^2$. All squares are disjoint within each parent and have area $M$. By the base and stem area bounds,
$$
 |S\setminus K|=|T\setminus K'|=E<M/5.
 \tag{16}
$$

### 5.4. The area and distance count

Consider an arbitrary isometry $g$. It cannot match one source square to two target squares, since in that case their centers would be at distance at most $4\sqrt2\,r$ by (13) applied to the two matches. The same argument with the inverse excludes two source squares matching one target square. Thus its geometric match relation is a partial injection of labels.

If $\alpha,\beta$ are distinct matched source labels with images $\gamma,\delta$, the triangle inequality and the circumradius estimate give
$$
 \big|\,|p_\alpha-p_\beta|-|q_\gamma^\varepsilon-q_\delta^\varepsilon|\,\big|
 \leq4\sqrt2\,r.
$$
By the strict forbidden-distance margin this is possible only if $\{\alpha,\beta\}=\{\gamma,\delta\}$ and the two labels belong to the same group. It follows that $g$ matches at most three source labels: once it matches two, every other matched source label must belong to their group. If it matches three, it matches the entire group to itself label by label, since the images of every unordered pair must be that pair and the intersection of the two pairs containing a specified label is that single label.

Now take *any* dissection of (15) with $k\leq5$ pieces $P_j$ and isometries $g_j$. Fix a source square $K_\alpha$. If none of these motions matches it to any target square, then the exact source cover and target containment imply
$$
 K_\alpha\subseteq\bigcup_{j=1}^k g_j^{-1}(T\setminus K').
$$
By measure subadditivity and isometry invariance, $M\leq kE\leq5E<M$, a contradiction. This uses only the measure of measurable ambient sets in (16), not additivity of piece areas, and is valid even for Jordan boundaries of positive area.

Consequently every one of the fifteen source labels is matched by at least one actual motion. Each motion matches at most three. This forces $k=5$, with five disjoint full triples of matched labels; every such triple is matched identically. Relabel the actual motions and source pieces as $g_0,\ldots,g_4$ and $P_0,\ldots,P_4$ by their respective groups. In particular (13)–(14) now hold for every actual motion, and the lower bound $d_J(S,T)\geq5$ is already proved.

### 5.5. Entire-marker ownership and exactness

Let $\alpha$ be in group $i$. For $j\ne i$, (14) and the circumradius bound put $g_j(K_\alpha)$ in the ball of radius $(C+\sqrt2)r$ about $p_\alpha+t_j$. By the wrong-motion horizontal and vertical exclusions in Section 5.3 this ball misses all target appendages and the target base, hence all of $T$. Since $g_j(P_j)\subseteq T$, we have $K_\alpha\cap P_j=\varnothing$. Likewise $g_j^{-1}(K'_\alpha)$ lies in the ball about $p_\alpha+t_i-t_j$ of the same radius, which misses all of $S$. Thus $K'_\alpha\cap g_j(P_j)=\varnothing$ for $j\ne i$. Exact covers now give
$$
 K_\alpha\subseteq P_i,\qquad K'_\alpha\subseteq g_i(P_i).
 \tag{17}
$$
This forces ownership of each full *closed* square, rather than of merely a large fraction or its interior.

Write $g_i(x)=A_i x+c_i$. By (17), $g_i(K_\alpha)\subseteq T$ and $g_i^{-1}(K'_\alpha)\subseteq S$. The correct-motion exclusions in Section 5.3, again using (14), isolate these images within the corresponding appendages:
$$
 g_i(K_\alpha)\subseteq E'_\alpha,\qquad
 g_i^{-1}(K'_\alpha)\subseteq E_\alpha.
 \tag{18}
$$
In particular each containment is in a vertical strip of width $2r$.

Since $\lVert A_i-I\rVert\leq Cr<1/4$, $A_i$ cannot be orientation reversing (a real planar orthogonal matrix of determinant $-1$ has eigenvalue $-1$). Thus it is a rotation by an angle $\phi$ with representative $|\phi|<\pi/2$, again by the norm bound. The horizontal width of a square of side $2r$ after this rotation is $2r(|\cos\phi|+|\sin\phi|)$, strictly greater than $2r$ when $0<|\phi|<\pi/2$. The first containment of (18) forces $\phi=0$. Now $A_i=I$, and the unchanged width of the square and its containment in the target strip force $(c_i)_x=d_i$.

For $i\geq1$, the uppermost height of $E_\alpha$ equals $Y_\alpha+r$, and that of $E'_\alpha$ equals $Y_\alpha+r+\varepsilon e_i$. The two containments (18), applied to the uppermost square heights, imply respectively
$$
 (c_i)_y\leq\varepsilon e_i,\qquad
 (c_i)_y\geq\varepsilon e_i.
$$
For group 0 use the lowermost height $Y_\alpha-r$ of both appendages; the first containment gives $(c_0)_y\geq0$ and the second gives $(c_0)_y\leq0$. Thus in every group
$$
 g_i(x)=x+t_i.
 \tag{19}
$$
The near estimates were used only to isolate the whole squares and their strips. Equation (19) is exact and does not follow by a limiting approximation of isometries.

### 5.6. The tensor discrepancy after augmentation

By orthogonal additivity and translation invariance, the fifteen appendages contribute equally to both parents:
$$
 \begin{aligned}
 D(T)-D(S)
 &=D(T_\varepsilon)-D(S_\varepsilon)
     +\sum_\alpha\big(D(E'_\alpha)-D(E_\alpha)\big)\\
 &=\sum_{j=1}^4 w_j\otimes(\varepsilon e_j)\ne0 .
 \end{aligned}
 \tag{20}
$$
The joining segments are all straight, so the orthogonal additivity used here is precisely that established in Section 4.

If $S,T$ admitted any polygonal Jordan dissection with at most five pieces, the forcing proof would apply to it and (19) would put all motions in the line-simple group $\Lambda_\varepsilon$. Lemma 2 would contradict (20). Hence $d_{\rm poly}(S,T)\geq6$. This excludes arbitrary new polygonal piece shapes and contact arrangements, as well as new isometries; none was assumed to preserve the construction's original contact graph.

## 6. Explicit finite polygonal upper bound

We give a three-piece rectangle dissection directly. Suppose two equal-area rectangles have heights $a<b<2a$ and widths $p>q$ with $pa=qb$. Place the source at $[0,p]\times[0,a]$ and the target at $[p-q,p]\times[0,b]$. In auxiliary linear coordinates $(t,y)$ with $t=x-(q/a)y$, let $D_0=b-a$ and $s(t)=a(p-q-t)/q$. Directly imposing the rectangle inequalities gives the following vertical slices in these coordinates:
 
| $t$ range | Source $y$ interval | Target $y$ interval |
|---|---|---|
| $[-q,0]$ | $[-at/q,a]$ | $[D_0-at/q,b]$ |
| $[0,p-q]$ | $[0,a]$ | $[s(t),a+s(t)]$ |
| $[p-q,p]$ | $[0,a(p-t)/q]$ | $[0,a(p-t)/q]$ |

Cut out the closed left-range triangle and translate it by $(qD_0/a,D_0)$ in the original $(x,y)$ coordinates. This preserves $t$ and adds $D_0$ to $y$. Cut out the closed triangle $0\leq t\leq p-q,\ 0\leq y\leq s(t)$ and translate it by $(q,a)$, preserving $t$ and adding $a$ to $y$. Keep stationary the closed remaining polygon consisting of the middle range $s(t)\leq y\leq a$ and the entire right range. The two triangles are nondegenerate; the remainder is a simple polygon since its lower graph is $s(t)$ followed by zero and its upper graph is $a$ followed by the decreasing affine upper edge, with positive gap except at the terminal tip. In particular $s(0)=D_0<a$. An invertible linear coordinate change sends these simple polygons to simple polygons. The source pieces give precisely its three indicated slice portions; in the target, the stationary middle portion $[s(t),a]$ and translated triangle $[a,a+s(t)]$ cover the middle slice, the translated left triangle fills the left slice, and the right slice is unchanged. The closed slices agree at transition lines, and interior overlaps are impossible (the open slice intervals are disjoint away from those lines). This proves the three-piece polygonal translation dissection. Reverse the construction when the source is the taller rectangle; equal heights need only one piece.

For the scaled parents, cut $S_\varepsilon$ into four vertical slabs, in target column order, of height $H=4\varepsilon$ and widths
$$
 a_j=\frac{w_j\varepsilon(4+e_j)}{H}.
$$
These widths are positive and sum to one by (8). Each slab and its target column have equal area; both height ratios are strictly less than two since all column heights are between $3\varepsilon$ and $5\varepsilon$. Apply the rectangle construction to each pair, with independent initial and final translations to its actual position. This gives at most twelve polygonal Jordan pieces covering both scaled bases exactly with disjoint interiors. Add the fifteen whole appendages $E_\alpha$ as fifteen additional polygonal Jordan pieces, translated by their $t_i$ to $E'_\alpha$. They meet the bases only along joining segments, so these are exact closed covers with disjoint interiors of (15). It follows that
$$
 5=d_J(S,T)<d_{\rm poly}(S,T)\leq12+15=27.
$$
This proves the theorem. $\square$

## 7. Scope

The proof is existential, with explicit finite matrix certificates and a convergent infinite choice of parameters; finite approximations to the length vectors are not asserted to furnish the exact counterexample. The only general background used is elementary real analysis, finite-dimensional linear algebra, vector-space tensor products, elementary topology of disks, and Lebesgue measure for the finite union bound. In particular no ergodicity theorem, polygonalization theorem, residual-graph classification, or result about regular polygons is assumed. The bound 27 is constructive, not asserted optimal; the proof does not settle the least possible Jordan piece count of any counterexample, or the analogous question for convex parents. Historical sources and the distinction from previously reported curved-cut constructions are recorded in [REFERENCES.md](REFERENCES.md).
