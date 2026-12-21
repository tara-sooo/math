# A triangle and a regular pentagon

**Theorem.** No three Euclidean motions, allowing independent flips, support fractional transport between an equilateral triangle and a regular pentagon of equal area. Any finite compact dissection with pairwise disjoint ambient interiors in each placement requires at least four connected components of the interiors in total. This is a mathematical proof with an [integer computation](check_five.cpp), without formal verification.

We use [component regularization and the local obstruction rules](interior.md#1-the-shorter-dependency-chain). The proof treats both assertions directly. Off finitely many nowhere dense frontiers a compact dissection assigns one label, and the inverse assignments agree at the corresponding images. For fractional transport use nonnegative densities summing to the host indicators with agreement along each motion, almost everywhere. In a finite argument take a generic point in an open disk to avoid the finitely many relevant exceptional sets under all words in use. In either model the closed geometric masks must cover both hosts.

## 1. Incidences and the two arrangements

The pentagon $H$ has unit circumradius and vertices at multiples of $72^\circ$. Write
\[
 a=\sqrt3/2,\qquad h=\cos36^\circ,\qquad
 \lambda=2\sin36^\circ,\qquad D_H=2\sin72^\circ,
 \qquad L^2=10\sin72^\circ/\sqrt3,\qquad R=L/\sqrt3 .
\]
Here $h,\lambda,D_H$ are the inradius, side and diameter of $H$, and $L,R$ the side and circumradius of the triangle $S$. Both $L$ and the altitude $3R/2$ exceed $D_H$ by the [rational checks](five_constants.py). Therefore the [forced sector argument](hexagon.md#1-forced-sectors) applies. Each triangle tip has a unique slot. Its cone of angle $60^\circ$ at the image apex $y$ describes the entire target mask upon clipping to $H$. The sector of radius $d=L-D_H$ is compulsory since other slots miss its source points at distances less than $d$ from that tip. Both ray lengths up to the far exits are at least $d$. On each source side the two incident lengths sum to at least $L$, since the opposite slot misses that side.

Count in a cone just the pentagon vertices **different from its apex**. Each vertex must be counted at least once. In fact at most one apex can be at a particular vertex. Two compulsory sectors there would overlap in an open set since $2\cdot60^\circ>108^\circ$, forcing two labels at the same target points. With one apex there, one of the incident side germs is missed by its cone, so closedness gives another slot containing the vertex. The argument also works if the apex lies along one of the incident supporting rays.

At most two vertices are counted by one cone, and if two, they are adjacent. Indeed a diagonal of the pentagon subtends an angle of at least $72^\circ$ from every other point in the closed unit disk, by the inscribed-angle theorem and the two circular segments, including angle $180^\circ$ on the open diagonal. Any three vertices include such a pair.

Hence there are only two arrangements, writing the vertices as $0,1,2,3,4$ in positive order. Choose polygon coordinates by a symmetry and name the slots in the indicated order.

| mode | slot 0 | slot 1 | slot 2 | axes of the local reference coordinates in degrees |
|---|---|---|---|---|
| 0 | 0,1 | 2,3 | 4 | 36, 180, 288 |
| 1 | 0,1 | 1,2 | 3,4 | 36, 108, 252 |

Indeed five incidences give two disjoint adjacent pairs and the remaining vertex. Six give exactly one repetition, hence two pairs meeting at the repeated vertex and the unique remaining pair. Reflection in the bisector interchanging slots 0 and 1, combined with the corresponding source reflection, preserves both modes. Thus it suffices to try zero, one or two negative signs among the first two (negative first), and either sign for the third. These are the six indices from zero to five, adding three for a negative third sign. No single-slot reflection is being used as a symmetry.

## 2. All far exits, including supporting rays

Divide coordinates by the reference unit $E'_i$ of the table. Put $\phi=36^\circ$ for a pair and $0$ for a singleton. Write $e(\theta)=\exp(\mathrm i\theta)$. The upper and lower counted vertices are $X=e(\phi)$ and $\overline X$ respectively, agreeing for a singleton. Put $Y=e(\phi+72^\circ)-X$. The two far exits on the extreme rays are
\[
        X+pY,\qquad \overline{X+qY},\qquad 0\le p,q\le1 .
\]
Indeed the [forward arc](hexagon.md#2-counting-hexagon-corners) runs in positive rim order from the lower exit to the upper, apart from a possible supporting leg continuing back to the apex. The apex itself adds no counted vertex. A different further vertex on the forward arc would have been counted. Both counted vertices of a pair lie on the arc of far exits, since the interior of a supporting leg has no vertices. The same holds for the one counted vertex of a singleton.

Let $U=e(t)$ be the axis of the cone. The directions from the apex to the two counted vertices are within $54^\circ$ of their respective radius directions, by the incident sides. Both are within $30^\circ$ of $t$. Intersecting the two ranges gives $|t|\le84^\circ-\phi$. At an upper supporting tangent the ray points from the next side toward $X$, with angle $\phi-54^\circ$, so $t=-(84^\circ-\phi)$ and $p=0$. The actual upper rim wing is then of fractional side length $\ell_+/\lambda$, where $\ell_+$ is the ray length. Similarly at a lower supporting tangent $t=84^\circ-\phi$, $q=0$, and the lower wing has length $\ell_-/\lambda$ in side units. Otherwise the wing fractions are $p,q$. This treatment includes an apex sitting at a vertex and pointing along a side.

On every intervening gap side, the upper wing of one slot plus the lower wing of its successor must have total fraction at least one. The only omitted gap is from 0 to 1 **in slot indices** in mode 1, where the pairs share a vertex. To see necessity, a forward arc covering a nontrivial part of a gap must pass one end on its way to a counted vertex. Only the two indicated slots count the gap ends. A supporting leg also counts its own far end, and isolated apexes cannot fill any open remainder. For example in mode 1 the two gap sides in vertex indices are $2$ to $3$ and $4$ to $0$.

For computing positions, put $P=\overline U(X+pY)$, $M=\overline U\,\overline{(X+qY)}$. The real-linear formulas implemented in “Sample” are
\[
  \ell_\pm=\Im(P-M)\ \pm\ \Re(P-M)/(2a),
       \qquad B=P-(a+\mathrm i/2)\ell_+ .
\]
Thus $E'_i U B$ is the image apex. These equations just solve the two ray equations by subtraction. The far-exit formula uses no rim extension along a tangent. Place the source vertices at $V_i=R E_i$ with $E_i=e(120^\circ i)$, possible by a symmetry of the triangle. As in the hexagon calculation let $C_s$ be identity or conjugation according to sign $s=+1,-1$. The motions and their inverses are
\[
 F_i(z)=E'_i U\big[B-C_s(\overline E_i(z-V_i))\big],
 \qquad G_i(w)=V_i+E_i C_s\big[B-\overline{E'_i U}\,w\big].
\]
The reach toward the next source tip uses $\ell_-$ for positive sign and $\ell_+$ for negative sign. The reach to the preceding tip uses the other one.

## 3. Bounds for the nine-dimensional calculation

Use radians for derivatives. The angle variable is $v=\sqrt3\tan(t/2)$, with
\[
        U=\frac{3-v^2+4a v\,\mathrm i}{3+v^2},
   \qquad t'=\frac{4a}{3+v^2},\quad |t'|\le2/\sqrt3,\quad |t''|\le\sqrt3/4 .
\]
The initial intervals for $v$ are symmetric, rounded out to $\pm0.7711589$ for a pair and $\pm1.5595458$ for a singleton, with four units of $10^{-7}$ enclosing each true extremum from the inside. Use $[0,1]$ for each $p,q$.

### Contraction

In “Shape” we evaluate the real-linear formulas of §2 at $(P,M)$ and on the three derivative pairs
\[
         (-\mathrm i P,-\mathrm i M),\quad
   (\overline U Y,0),\quad (0,\overline U\overline Y).
\]
This computes the values and partials in $t,p,q$. For the $v$ column multiply the angular derivative by $t'$. For the rotated apex use $(UB)_t=\mathrm i UB+UB_t$.

Each of the maps from a **single** argument $P$ or $M$ to $B$ or either reach has operator norm at most $2/\sqrt3$. For a reach this is the row norm, and for $B$ the two maps are projections onto a ray along the other ray, with angle $60^\circ$. Thus $B$, both reaches, and their first two angular derivatives have norm bounded by $4/\sqrt3<2.31$, since both unrotated exits have norm at most one. First wing derivatives and mixed angular-wing derivatives are bounded by $2\lambda/\sqrt3<1.36$. In particular for $UB$ the first and second angular bounds are $4.62,9.24$, with mixed bound $2.72$. All pure wing second derivatives and the $p,q$ mixed derivative vanish.

For radii $r_v,r_p,r_q$ about the box center, the affine Taylor **upper** bounds on the pentagon support margins at the apex and on the reaches therefore need additions at most
\[
    9 r_v^2+4r_v(r_p+r_q),\qquad
    3 r_v^2+2r_v(r_p+r_q)
\]
respectively. Use each upper bound and the four-pass affine contraction of [the hexagon calculation](interior.md#2-removal-of-provably-infeasible-parts-of-a-box). Explicitly, if the maximum is $b$ and the threshold is $c$, a coordinate of coefficient $d\ne0$ can move at most $(b-c)/|d|$ from its maximizing end. Reject when $b<c$. The apex threshold is zero. For two incident reaches with affine maxima $b,b'$ require $\min(D_H,b)+\min(D_H,b')\ge L$ and contract the first with threshold $L-\min(D_H,b')$, and conversely.

For a gap, allow the upper tangent possibility if the tilt box reaches the upper-tangent band and $p=0$ is possible. Its allowed upper coverage is then bounded by the maximum of the box upper endpoint of $p$ and the affine upper bound on $\ell_+$ divided by a lower bound on $\lambda$. Use the reflected rule for the next lower wing. Reject if the sum of upper coverages is less than one, and lower-bound any ordinary fraction by one minus the opposite upper coverage. If even the two ordinary maxima sum to less than one, at least one tangent is necessary. If only one side permits it enforce its four-unit angle band and zero exit fraction. The two tangent-possibility flags can be retained from before contraction within the same gap, since contracting the opposite ordinary lower bound does not produce a new possibility.

### Probes

Use the [directional test](interior.md#3-error-along-a-chosen-direction) with $E'_i U$ as the target multiplier before the brackets. For clarity let $\delta\ge1.16 r_v$, $P_*=r_p B_p,\ Q_*=r_q B_q,\ T_*=\delta B_t$. Take
\[
 b_F=6\delta^2+3\delta(r_p+r_q),\qquad
 b_G=2\delta^2+2\delta(r_p+r_q).
\]
Indeed at a fixed point of $S$ the second angular derivative of $F_i$ has norm at most $9.24+L<12$ and at a fixed point of $H$ that of $G_i$ at most $2.31+1<4$. The mixed bounds are $2.72$ and $1.36$. For the scalar change in either motion use
\[
       e=\delta+\max(|P_*+Q_*|,|P_*-Q_*|)+|T_*|+b_G .
\]
This bounds the change for the inverse on the unit disk. It bounds the change for the forward map whenever the true or nominal output is in $H$, by comparing inverses at that output. For a directional test on a forward output use the sum of absolute projections of $E'_i U P_*, E'_i U Q_*, E'_i U T_*+\mathrm i\delta F_i(z)$, plus $b_F$. On an inverse output use the corresponding projections of $E_i C_s$ applied to $P_*, Q_*, T_*+\mathrm i\delta\overline{E'_i U}\,w$, plus $b_G$. For a two-step test transfer the second normal by its nominal transpose for the first error and add $\delta_{\rm second} e_{\rm first}$ to the two errors as in (4) of the cited proof. This test is used only at nominally interior intermediate positions.

The probes are actual fixed grid points. Only strict tests with slack are used. A root with no possible image gives a miss. Two different images which are interior with every other return strictly exterior force two different labels on the root. This applies in both directions. In the recursive version also remove an option if at the opposite point some other legal step must be used, certifying that step by ruling out all competing returns at its image. Iterate only to the indicated finite depth. More precisely a recursive call assumes the site's arrival is legal. It proves the arriving label has zero weight by exhibiting a different step into the other interior whose competing returns all miss or have zero weight by shorter calls. Thus the exhibited step has weight one at both ends. The outer test requires each possible first label to be ruled out this way or to miss. Generic points in a small open neighborhood justify all statements at once by §1 of [the hexagon proof](interior.md), including when a nominally possible site lies near a host boundary. The recursive error at each new point is the incoming positional bound plus $e$ and the numerical allowance. For an inverse with an uncertain input compare first at the true legal input, then propagate the input error by the nominal isometry. For a forward map with nominal interior output use that output, or assume the true output legal when proving a miss. Otherwise leave the option undecided. No distinctness of the recursive word images is required.

## 4. Numerical margins

The scale $D$ is $10^7$. An error unit below means $1/D$. The [constant check](five_constants.py) uses exact rationals and integer square roots. It checks the one-unit allowances for $a,R,h$, the coordinates of the regular stars, downward $L$, upward $D_H$, downward $\lambda$ for the tangent quotient and the tilt intervals. The support tests evaluate the minimum of the inward signed distances to the three triangle or five pentagon sides. For instance the pentagon support maximum at $(x,y)$ is
\[
  \max(-x,\ x\cos36^\circ+|y|\sin36^\circ,\
                -x\cos72^\circ+|y|\sin72^\circ).
\]
The following bounds include integer truncation toward zero. Vector errors are Euclidean.

* A scaled complex product loses less than two units from the final divisions, a dot product at most one. In “tilt” the stored square costs at most one. The real numerator error from this square and the denominator perturbation each cost at most $1/3$ in the quotient, since the exact quotient has absolute value at most one. In the imaginary numerator the constant error costs at most $4(1.56)/3$ in the quotient. Including divisions gives vector error below six. The derivative $4a/(3+v^2)$ costs below four.
* The endpoint vectors before rotation cost below seven units from the vertex and increment coordinates and multiplication by the fraction. The arguments of each “Sample” cost below 16 each, using the preceding multiplier errors and the unit endpoint bound (for an increment use norm below $1.18$ and coordinate errors below four in norm). On exact inputs the norms of the two partial operators are below $1.16$. The final division in forming the reach difference term costs at most one plus the error in $1/(2a)$ times a real difference of norm at most $2.36$, below four units in total. The ray multiplication then costs below six more including the ray constant. Thus the reaches and $B$ in all four samples cost below 55 each.
* In the contraction allow 80 for $UB$, 200 for each of its first $t,p,q$ derivatives, and 300 for the angle derivative after conversion to $v$. The rotated support normal costs below seven, and the position and derivative norms are below six, so 400 per center value or coefficient suffices. Reach coefficients satisfy the same bounds. Even on the largest box $r_v\le1.56$, $r_p+r_q\le1$. The 4200 units added to the upper bounds exceed the combined errors, including truncation of the quadratic allowance. Each affine maximum adds two units after division. Coordinate contraction rounds the allowable movement outwards by an additional unit, and the tangent quotient adds two units. These rules cover all real parameters between the grid endpoints.
* In the motion calculation the stored $\delta$ itself is the chosen bound. On a tested box $e\le1/3$, hence $\delta\le1/3$. The scaled derivative vectors before rotation each cost below 65 units. Even before this test $\delta<1.82$, so the angular vector costs below 110. The norm overestimate $\max(|x|,|y|)+.42\min(|x|,|y|)$ is valid by convexity on a quadrant sector, is Lipschitz with constant below $1.1$, and is rounded up. The 600-unit addition covers the errors for the two norm terms. Both scalar remainders are rounded up.
* For one evaluation the model apex costs below 100, the multiplier below 30 and the source vertex below six. The relative operands have norm below ten. In the recursive branch $e<1/20$ and at most eleven steps are used, with error at most $11(.05+.00085)<.56$. An uncertain intermediate nominal input with margin at least $-.56$ is in the corresponding enlarged regular polygon of circumradius less than three. The other inputs are ordinary host points, or nominally interior, and $|B|<2.31$. Thus 500 units suffice per evaluation, 1100 for a two-step model composition. For the directional tests the two rotated wing vectors and the rotated angular derivative each cost below 130. The extra rotation term costs below 600, including the use of a nominal intermediate image times $\delta$ and all product truncations. The transferred normal costs below 50, acting on scaled vectors of total norm less than six. Thus 1700 per projected error suffices. The 8500-unit pad covers both projected errors, the two-step evaluation, the additional product division, support coordinates and comparisons. The scalar recursive test adds that pad per step, with previous positional errors propagated at unit rate.
* The largest initial quadratic margin addition is below 29, each affine coefficient below seven in absolute value, and each affine upper maximum below 60 in absolute value. Products in the contractions, including slack times $D$, fit signed 64 bits. The motion and projection bounds above give the same conclusion for the remaining expressions, with $4(60D)^2<2^{63}$. The run counts are also well within range.

## 5. Replay

Compile the [verifier](check_five.cpp) with and without the recursive rule. Run the following from this directory. The two versions use exactly the same geometric reductions. The recorded runs used separate sources whose preprocessed code was compared with these two options.

~~~sh
set -e
python3 five_constants.py
g++ -std=c++17 -O3 -DSIMPLE check_five.cpp -o short5
g++ -std=c++17 -O3 check_five.cpp -o full5
for z in 00 02 03 05 10 11 14; do
    ./short5 "${z%?}" "${z#?}" 0 1
done
for z in 01 04 12 13 15; do
    case "$z" in
        01|13) for j in 0 1; do ./full5 "${z%?}" "${z#?}" "$j" 2; done ;;
        *) ./full5 "${z%?}" "${z#?}" 0 1 ;;
    esac
done
~~~

Each node first permits the stated contractions at the selected depths. From depth 19 the verifier may test a subset of probes, depending on motion uncertainty. Absent a proof of infeasibility it bisects one parameter with both children closed. Changing the order or number of probes only affects runtime or the ability to finish. Reaching the unresolved width or depth limit is a failure. The respective depth limits are 72 and 86. The optional division into two processes is by the residue of the depth-16 node number starting at zero in depth-first order, counted on entry before any test there. The upper tree is identical in each part because probing and probe reordering begin later.

The [output](check_five.txt) lists mode, sign index, part, number of parts, depth-16 roots encountered $V$ and taken $O$, total visits, geometric deletions, misses, other probe deletions, unresolved leaves, and maximum depth. Visits plus one equal twice the sum of the four leaf counts plus $V-O$. All 12 mode/sign combinations occur. In each split the $V$ values agree and the two $O$ values sum to $V$. In the 14 rows there were 401,798,178 visits including the repeated upper trees, maximum depth 61 and zero unresolved leaves. Thus every allowed triple is excluded.
