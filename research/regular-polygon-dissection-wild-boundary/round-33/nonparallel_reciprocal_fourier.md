# Reciprocal-vector exclusion for nonparallel three-motion poses

Let S,T be centrally symmetric about the origin, contained in the closed unit disk B, with equal area A. Write f_i(x)=R_i x+t_i for three isometries, allowing either orientation. If a supported fractional area allocation exists, then for any vector xi satisfying
   xi·(t_i−t_0) in 2π Z for i=1,2
one has
   |sin(xi·t_0)| |F_S(xi)| <= A max_i |(R_i^T−I)xi|,              (1)
where F_H(xi)=integral_H exp(i xi·x) dA. In fact, the target Fourier integral is the sum of the three integrals exp(i xi·(R_i x+t_i)) against the source label measures. After replacing each R_i by I it equals exp(i xi·t_0) F_S, since the displacement phase is common and the measures sum to area on S. The replacement error is bounded by the stated maximum times A using |x|<=1 and |exp(iu)−exp(iv)|<=|u−v|. Both host transforms are real by central symmetry, so take imaginary parts. This requires two independent displacement differences only for a full-rank reciprocal lattice of possible xi, not for the inequality itself.

## Explicit rejected plane-dense, strict solid-cover poses

For S,T take centered regular 24- and 26-gons of equal area, with circumradius of the 24-gon one and each with a vertex on the positive x-axis. The 26-gon also has circumradius at most one: n sin(2π/n) is strictly increasing for n≥3, since sin t−t cos t has derivative t sin t>0 on 0<t≤2π/3. Both polygons contain sqrt(.98)B. For the 24-gon use cos²(π/24)≥1−(π/24)²>.98. For the 26-gon, the squared inradius is (12 sin(π/12))/(26 tan(π/26)), bounded below by
   [1−(π/12)²/6] [1−(π/26)²/2] > .98.
Here use sin u≥u−u³/6, cos u≥1−u²/2 and sin u≤u.

Set
 t0=(3/4,0), t1=(−3/8,3sqrt(3)/8), t2=(−3/8,−3sqrt(3)/8).
Let R0 be either I or H(x,y)=(x,−y); let R1,R2 be direct with rational half-angle tangents 1/500 and −3/1000. Their angles have magnitudes <.006, and both are nonzero and different. Set xi=(16π/9,0). This satisfies the resonances, since xi·t0=4π/3 and xi·t1=xi·t2=−2π/3. The R0 choice fixes xi so gives zero error; the maximal other error in (1) is < .006·16π/9 < .034.

The unit disk Fourier integral divided by π is
  sum_{j>=0} (−q)^j/(j!(j+1)!), q=|xi|²/4=64π²/81.
This follows by the even disk moments. From 3.1415926<π<3.1415927 obtain 7.7982<q<7.7983. The alternating terms decrease from j=2 onward, so upper bound by the sum through j=8. Substitute 77983/10000 for q in even terms and 77982/10000 in odd terms: this rational result is less than −119/1000 (direct multiplication, numerical display −.1198995). The loss from replacing the disk by S is at most .02π. Thus |F_S|>.099π, and the LHS of (1) is > (sqrt(3)/2)·.099π > .085π, contradicting its bound < .034A ≤ .034π.

The poses nevertheless give strict solid cover in both directions. For every x∈B of norm r, choose an equilateral direction t_i of length tau=3/4 opposite to x within angle π/3. Then |x+t_i|²≤r²+tau²−r tau≤max(tau²,1+tau²−tau)=13/16 (convex in r). The same holds for −t_i. Forward, the norm differs from this by < .006 for i=1,2; for i=0 it is exactly the same even for H because H fixes t0. Inverse, |f_i^-1(x)|=|x−t_i| exactly. Hence both selections land within sqrt(.98)B. This is a support cover, not fractional admissibility.

For full planar density normalize by f0^-1. In the direct case the other two normalized translations are u1=t1−t0 and u2=t2−t0, with equal negative horizontal coordinate −9/8 and opposite vertical coordinates ±3sqrt(3)/8. The two normalized rotations have distinct angles, and their product order matters: the vertical component of u1+R1u2−u2−R2u1 is negative. For each of the two terms (I−R2)u1 and (R1−I)u2, the vertical component is a negative part (9/8)|sin θ_i| plus positive part (3sqrt(3)/8)(1−cos θ_i); the former strictly wins because (1−cos θ_i)/|sin θ_i|=|tan(θ_i/2)|≤.003. Thus their quotient gives nonzero translation. R1 has infinite order: its rational cosine lies in (1/2,1), and rational twice-cosine of a root of unity is an integer.

In the mixed case each of the other two normalized motions has linear part H R_i and offset H u_i. The square of the first is a translation with horizontal component
  (1+cos θ_1)(−9/8) − sin θ_1 (−3sqrt(3)/8),
strictly negative. The product of the two normalized reversers has linear part R_2 R_1^-1, whose cosine is rational and in (1/2,1) (nonzero small angle), so its angle is irrational modulo 2π. In either signature the conjugates of a nonzero translation by an irrational rotation have closure containing a circle of translation vectors, and differences contain a disk. This gives full-plane translation closure of the actual relative group.

All solid-cover and exclusion inequalities have strict margins. Additionally the two displacement differences are independent, so the reciprocal vector satisfying the same fixed pair of integer phase conditions varies continuously under small displacement changes. Thus for each orientation signature there is an open family of strict solid-cover, fractionally excluded nonparallel poses, not just an isolated example. The theorem makes no claim that this exhausts either orientation signature.

The [independently replayed rational coefficient](reciprocal_fourier_replay.log) uses the displayed two rational endpoints (77982/10000,77983/10000) and the partial sum for (j=0,ldots,8). The remaining estimates are the classical analytic inequalities stated above.
