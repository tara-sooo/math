# Two opposite-side hits require distinct square corner tiles

**Local geometric theorem for the actual triangle--square problem.** Keep the unit-square notation of [the strict opposite supporting-line theorem](triangle_square_no_three_opposite_hits.md): the source side and altitude are \(L=2/3^{1/4}\) and \(h=3^{1/4}\), and \(y_i=f_iv_i\) is the unique actual apex of label \(i\). Call \(i\) *remote* if its source material actually contains a point of the opposite true source side. There are at most two remote labels by the preceding theorem. Put
\[
                   \eta=1-\sqrt{\sqrt3-1}<.145.
\]
The four closed square corner tiles have sidelength \(\eta\), square corners as outer vertices, and sides parallel to the sides of the square.

**Claim.** If \(i,j\) are two remote labels, their apices belong to **two different corner tiles**. In particular \(|y_i-y_j|\ge1-2\eta>.71\); the images of respective opposite-side hits belong to the antipodal tiles and hence are separated by the same bound. No requirement to own any square corner, or to have an apex on the square rim, is made. The conclusion is about realized connected cores, not arbitrary fractional allocations.

## 1. Forced caps from a single remote label

Let \(i,j,k\) be distinct and \(i\) remote. Let \(D_i=f_i^{-1}Q\) denote the whole inverse square. By [the source-arm/degeneracy theorem, §2](https://github.com/tara-sooo/math/blob/e5edbe92a9223ee5fadc1dac5027f825d8c2b5df/research/regular-polygon-dissection-wild-boundary/round-37/triangle_square_physical_source_arms.md), \(A_j\cap A_k=K\subset A_i\subset D_i\). Each connected component of \(S\setminus D_i\) therefore lies in just one of \(A_j,A_k\). This observation also identifies the *whole* compulsory polygonal caps. A point outside \(D_i\) violates one square supporting inequality. By convexity, the corresponding open halfplane cap of \(S\) is connected and contains a triangle vertex; it cannot contain \(v_i\), and cannot contain both \(v_j,v_k\), as \(D_i\) meets their joining side. Thus the point belongs to the same forced component as the single vertex of that cap. The vertices \(v_j,v_k\) are both outside \(D_i\), because any two source vertices are \(L>\operatorname{diam}Q\) apart. Consequently there are precisely two nonempty components, one at each vertex, and they have their respective unique owners. Equivalently all caps cut off by one of the four supports are forced, with full open interior. No unspecified part of a third feasibility mask needs to be subtracted.

If a unit source side direction from \(v_i\), in slot \(i\)'s target coordinates, is \(w\) and points towards \(f_iv_j=y_i+Lw\), the distance from \(v_j\) to \(D_i\) is at least \(L\|w\|_\infty-1\). In particular the full triangle sector of this radius at \(v_j\) belongs to \(A_j\): it is connected, contains \(v_j\), and misses \(D_i\) in the open radius. This is the strengthened tip-sector rule for a *single* actual remote slot. The other core could be geometrically eligible there, but is not its physical owner.

## 2. If the apices land in the same corner tile

For \(i\) remote take a target image \(x_i\) of its opposite-side hit. Then \((x_i-y_i)\cdot n_i=h\) and \(|x_i-y_i|\ge h\), where \(n_i\) is the unit axis pointing into its triangle. Since each coordinate difference is at most one, both coordinate differences are at least \(\sqrt{h^2-1}\) in absolute value. Thus \(y_i,x_i\) belong to diagonally opposite corner tiles. If two remote apices are in the same tile, use a square symmetry to make it the bottom-left tile.

For each such label write \(y=(s,t)\), \(0\le s,t\le\eta\), \(n=(a,b)\) and \(a=\sin\theta,\ b=\cos\theta\), measuring \(\theta\) from the positive vertical. Both components of \(n\) are strictly positive: if one is nonpositive the maximum projection from this tile to any point of \(Q\) is at most \(\sqrt{1+\eta^2}<h\). In particular \(0<\theta<\pi/2\), and
\[
         as+bt\le D=a+b-h,\qquad D\ge0.                   \tag{1}
\]
The two true side rays have angles \(\theta\pm\pi/6\). Write
\[
 c(\theta)=\min\{\cos(\theta-\pi/6),\ \sin(\theta+\pi/6)\},\qquad
 r(\theta)=L c(\theta)-1 .
\]
For either side ray \(\|w\|_\infty\ge c(\theta)\). By §1 the other remote label's own true tip has a compulsory sector of radius \(r(\theta)\). In particular the two compulsory sectors have *interchanged* radii; this does not assume that the remaining label is remote.

## 3. A one-variable test for two compulsory sectors to overlap

Use the fixed target diagonal \((q,q)\). For the sector with angle \(\theta\), let \(q_0\) be the first coordinate at which the positive diagonal enters its infinite 60-degree cone. Condition (1) implies that the diagonal direction is strictly between its side rays: it makes angle at most \(\arccos(h/\sqrt2)<30^\circ\) with the cone axis. Along that diagonal the interior-cone condition is therefore \(q>q_0\). The two affine half-plane inequalities of the cone express \(q_0\) as the maximum of two affine functions of \((s,t)\).

For \(s\ge t\), the first encounter is along the ray inclined at \(\beta=\theta-\pi/6<\pi/4\) to the vertical. Its length and diagonal parameter are
\[
 d=\frac{s-t}{\cos\beta-\sin\beta},\qquad q_0=t+d\cos\beta.        \tag{2}
\]
At \(s=t\) take \(d=0\). For \(t\ge s\), swap the square coordinates, replacing \(\theta\) by \(\pi/2-\theta\); \(r\) is unchanged. At the offset vertex \((D/a,0)\) of (1), let
\[
 e(\theta)=\frac{a+b-h}{a(\cos(\theta-\pi/6)-\sin(\theta-\pi/6))}.
\]
The following uniform (deliberately nonoptimized) estimates hold whenever \(a+b\ge h\):
\[
          r(\theta)>.215,\qquad e(\theta)<.21,\qquad
                         \sqrt2\,e(\theta)<r(\theta).                \tag{3}
\]
A complete certification using only rational arithmetic is below. Equation (2) gives \(d\le e(\theta)\) for \(s\ge t\), and the symmetric analogue otherwise. To bound \(q_0\) on the whole offset triangle, its convexity noted above suffices: test \((0,0),(D/a,0),(0,D/b)\). The parameters there are \(0,\ e(\theta)\cos\beta\), and the corresponding symmetric value. Consequently, for every permitted offset,
\[
                 d<.21,\qquad q_0<r(\theta)/\sqrt2.                 \tag{4}
\]

Use subscripts 1,2 temporarily for the two remote slots. At the entry \(q_{0,i}\) of each cone, the point on the diagonal is within distance \(d_i<.21<r_j\) of its own apex. Thus \(q_{0,i}\) is strictly before the *last* exit from the disk of radius \(r_j\) about that apex. This same disk also contains the diagonal point with parameter \(r_j/\sqrt2\): both coordinates of the apex are in \([0,\eta]\) with \(\eta<.145<.215/\sqrt2\), so both coordinate differences there have absolute value at most \(r_j/\sqrt2\). Hence the disk's last exit is at or after \(r_j/\sqrt2>q_{0,j}\), by (4). Both entry parameters are therefore strictly before both last exits. Since for each slot its own entry is in the *open* disk, all sufficiently near parameters beyond \(\max(q_{0,1},q_{0,2})\) belong to both open disks and to both open cones. They are in the square interior (one may take \(q<1\); (3) and the definition \(r\le L-1\) give \(q_{0,i}<1\)). Their distance to either apex is less than \(L-1<h\). A genuine open ball therefore belongs to the interiors of both compulsory transported materials, a contradiction. This proves the claim.

## 4. Exact rational arithmetic for (3)

Put \(z=\tan(\theta/2)\in[0,1]\); \(a=2z/(1+z^2)\) increases and \(b=(1-z^2)/(1+z^2)\) decreases. Write \({\rm lo},{\rm hi}\) for their endpoint extrema on a rational interval. For positive \(D\), an upper bound for \(e\) uses the numerator \(a_{\rm hi}+b_{\rm hi}-1.316\) and the denominator \(a_{\rm lo}\) times a lower bound for
\[
 \cos(\theta-\pi/6)-\sin(\theta-\pi/6)
       =[(\sqrt3+1)b-(\sqrt3-1)a]/2 .
\]
A lower bound for \(r\) uses \(L>1.519\), \(\sqrt3>1.732\) and the two individual lower endpoint coordinates. Intervals certified not to satisfy \(a+b\ge h\) may be skipped. The following standalone Python 3 code uses exact fractions in every test. All 1,000 intervals include both endpoints; 450 require the three inequality checks. To remove any requirement for a numerical library, even the radicals are bounded by explicit rational numbers, verified by taking squares or fourth powers.

~~~python
from fractions import Fraction as F

hlo, sl, su = F(1316,1000), F(1732,1000), F(1733,1000)
Llo, rt_hi = F(1519,1000), F(1415,1000)
assert hlo**4 < 3 and (F(2)/Llo)**4 > 3
assert sl**2 < 3 < su**2 and rt_hi**2 > 2
def a(z): return 2*z/(1+z*z)
def b(z): return (1-z*z)/(1+z*z)
visits = 0
for k in range(1000):
    z,w = F(k,1000), F(k+1,1000)
    al,au,bl,bu = a(z),a(w),b(w),b(z)
    numer = au+bu-hlo
    if numer < 0: continue
    denom = ((sl+1)*bl-(su-1)*au)/2
    r = Llo*min(sl*bl+al, sl*al+bl)/2-1
    assert al > 0 and denom > 0 and r > F(215,1000)
    e = numer/(al*denom)
    assert e < F(21,100) and rt_hi*e < r
    visits += 1
assert visits == 450
print(visits)
~~~

The code prints \(\mathtt{450}\); the proof itself has no multidimensional pose search. It uses closed tiles, strict interior overlap and the full allowed isometry model. This restriction does not exclude two remote apices in *different* tiles, a single remote apex, or the zero-remote case.
