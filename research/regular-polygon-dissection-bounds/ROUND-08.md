# Round 08 — Hexagon/decagon terminal proof and reconstructed octagon W=2 exclusions

2026-12-12 JST. The preceding Round 08 research session stopped before committing its manuscript. Sections 1–6 preserve the recovered and rerun principal proof; §7 reconstructs the octagon subgroup and area exclusions reported before interruption. The uncommitted manuscript is not available verbatim.

## 1. Fixed inputs and scope

Use the arbitrary-Jordan model and the paper lemmas in R1–R7, at commits 8df2ee86f87b8aafe61d18b28c48362abf310c8b, 0b7627efe171387d3a88182441cff7c454a94933, 8a3a60a6c0c1405c766506129361263c27db3162, 5312e2a3ae663ba4b4cc9fc53d54bd478cddf301, c52c534d68cf80b8758e04b5265b6fb65fa8d6fb, 6d00444a1a3aa0c7e34cccbf0986f82b4d549372, and 8769867cb1daee4105460faa9affc63826b51d0f, respectively. In particular R7 §4 reduces a hypothetical four-piece hexagon/decagon dissection to two no-cross mixed-annulus profiles, each satisfying R7 §1.4 PARHEX. R7 §1.2 HSTAR supplies the actual straight branch rays. These are fixed paper inputs, not independently audited here.

The independent [construction R1](https://github.com/tara-sooo/math/blob/243e16892cafe718b020e0137c25a8ab66d861fe/research/regular-polygon-dissection-constructions/ROUND-01.md) was read in the interrupted session. Its exact witnesses for (3,6), (4,6), (4,12) certify upper bounds 5,5,6. Its fixed-motion, one-merge and four-straight-ray fan exclusions are restricted results; they are not unrestricted lower bounds. The construction branch is not edited.

**Recovered result:** d(6,10)>=5, relative to the fixed R7 reduction, by the exact interval certificate below. This is a computer-assisted geometric proof, not a purely symbolic terminal proof, and not a numerical optimization. No large exterior matching enumeration occurs. The code exhausts continuous geometry by certified interval subdivision.

## 2. Two tripods: geometric conditions

Normalize the hexagon side to 1. In either R7 §4 residual profile, PARHEX forces two distinct trivalent internal branches of the decagon, each having three straight rays with angles 120 degrees. Their lengths are (x,1,1) and (1-x,1,1), where 0<x<1. The two branch sites belong to distinct complementary disks.

Use the finite regular return interval collars of R1 §1.2 and the endpoint tracing of R7 HSTAR, not arbitrary supporting lines. Each forced ray of the stated length is the image of a regular open return interval on an actual owner boundary. Its open interval is ordinary: it cannot contain an original multi-owner site. Indeed at such a site an interior point of a selected straight carrier would be a singular through state, not an ordinary interior state of that itinerary. At an ordinary point the two incident real owners have coincident boundary collars, with opposite internal sides. Thus two of these open straight rays cannot cross transversely, and one cannot contain the other branch site in its open interval. This does not forbid coincident ordinary seams, or all meetings of closed segments at endpoints. The certificate uses only these two forbidden events. Distinctness of the branch sites is essential.

For equal area, the decagon circumradius squared is 3sqrt(3)/(10 sin(pi/5)). It is strictly smaller than R^2 for R=941/1000. For an exact rational check, sqrt(3)<1733/1000 and sin(pi/5)=sqrt(10-2sqrt(5))/4>47/80, using sqrt(5)<2237/1000. The resulting upper bound 3*(1733/1000)/(10*(47/80)) is less than R^2.

The following lemma suffices.

**TRIPOD-941.** In a disk of radius R=941/1000 two tripods of the preceding lengths and directions, with distinct branch sites, necessarily have a transverse intersection of two open arms, or one branch site lies in the open arm of the other.

### 2.1 Bounding the entire continuous parameter domain

For a tripod whose short arm has length s, the endpoints in its own frame are (s,0),(-1/2,+h),(-1/2,-h), h=sqrt(3)/2, relative to its center. For s>=81/100 this triangle is acute. Its minimum enclosing circle is its circumcircle, whose radius is (s^2+s+1)/(2s+1). This function increases for s>=81/100 and its value at 81/100 is greater than R. Therefore each short arm has length less than 81/100; complementarity gives both lengths greater than 19/100. We may use the weaker lower bound 18/100 below.

Translate the enclosing disk center to the origin, rotate so that the first short arm points along (1,0), and use local coordinates (u,v) and (w,y) for the two branch sites in their respective short-arm frames. The two unit endpoints of the first tripod imply

    (u-1/2)^2+(|v|+h)^2 <= R^2.

The second has the identical inequality in w,y. In particular u,w>13/100, since (37/100)^2+3/4>R^2, and |v|,|y|<75/1000, since h+75/1000>R.

The short endpoints imply u+x<=R and w+1-x<=R, so

    u+w<=2R-1,  x>=1-R+w,  1-x>=1-R+u.

Also u,w< R-19/100 <76/100. Interchange the tripods, if necessary, so u<=w. Then u<=441/1000. Reflect the entire diagram, if necessary, so the relative angle phi of the second short-arm direction is in [0,pi]. In its two halves write

    cos(phi)=sg*(1-t^2)/(1+t^2),
    sin(phi)=2*t/(1+t^2),
    sg in {+1,-1}, t in [0,1].

These symmetries do not change the disk or the geometric exclusions. The closed boxes used in the certificate contain all possible normalized configurations, even the boundaries of the parameter regions.

### 2.2 Very close centers are impossible

For two tripods with all arms at least r=18/100 and distinct centers separated by d<15/100, consider the three unit rays of the first tripod and the negatives of the three unit rays of the second. Their directions alternate on the direction circle (allow coincidences); successive differently labeled directions have angular separation at most 120 degrees. A vector D from the first center to the second, if not on one of these directions, lies strictly in a cone spanned by two such adjacent directions a,-b. Write D=ta-sb, t,s>0. For a cone angle gamma<=120 degrees, each coefficient is at most |D| if gamma<=90 degrees, and at most 2|D|/sqrt(3) otherwise, by the sine rule. In either case each coefficient is strictly less than r, since 4*(15/100)^2<3*(18/100)^2. The arms intersect in their open interiors transversely. If D lies on a direction of either set, the other center is in an open arm, also forbidden. Coincident direction sets are handled by choosing adjacent directions of different labels. This proves the close-center rejection.

### 2.3 Other exact box rejections

Let A_i be the three unit directions in the first frame, B_j their rotations by phi, and D the vector between centers. For each box evaluate rational intervals enclosing these variables and expressions.

(1) Reject if u>w throughout, or u+w>2R-1 throughout.
(2) Reject if either squared unit-endpoint bound is violated throughout.
(3) Reject if |D|^2<(15/100)^2 throughout, by §2.2.
(4) For a pair of rays a,b, solve ta-sb=D. If det(a,b) is bounded strictly away from zero, the numerators are det(D,b),det(D,a), with the same denominator det(a,b). After choosing its positive sign, reject if both coefficients are strictly positive and strictly less than the certified lower arm lengths. This is an open transverse crossing throughout the box.
(5) Let p=dot(a,D), h0=det(a,D). For a test length delta in {0.01,0.03,0.06,0.12,0.18}, suppose delta<p<l_a-delta, where l_a is a lower bound for the first arm's length. If the signs of h0+delta det(a,B_j) are strictly opposite for two rays of the second tripod, then the second center either lies on the first line (and in the open arm), or one of those two rays crosses it transversely before distance delta. The projection of the crossing point on the first line lies strictly between 0 and l_a by the projection margin. Each second arm is at least delta. This rejection remains valid in the exact center-on-arm limit. Apply it in both directions. No criterion rejects mere endpoint contacts or collinear overlap indiscriminately.

The short-arm length lower bounds used in (4),(5) are max(18/100,1-R+w) and max(18/100,1-R+u), with lower interval endpoints for w,u. The two other arms have length 1.

If none applies, split the widest weighted coordinate interval into two overlapping-at-boundary closed halves. Verify both children. All tests are sufficient rejection tests; there is no inference from the failure to find a configuration. An unresolved box at depth 60 returns failure.

## 3. Reproducible exact certificate

Extract the following C++17 block to trip941.cpp and run:

    g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all trip941.cpp -o trip941
    ./trip941

Requires GCC or compatible compiler supporting signed 128-bit integers. Every interval endpoint is an integer multiple of 10^-12. All products and reciprocal numerators are computed in signed 128-bit arithmetic; division rounds outward, including negative values. No floating-point predicate is used. Assertions remain enabled. The sqrt(3)/2 enclosure is verified by integer squares.

```cpp
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using Z=__int128_t;
using J=int64_t;
constexpr J S=1000000000000LL;
J fl(Z a,Z b){assert(b>0);Z q=a/b,r=a%b;if(r<0)--q;assert(q>=INT64_MIN&&q<=INT64_MAX);return (J)q;}
J ce(Z a,Z b){return -fl(-a,b);}
struct I{J l,h;};
I rat(J a,J b=1){return {fl((Z)a*S,b),ce((Z)a*S,b)};}
I operator+(I a,I b){return {a.l+b.l,a.h+b.h};}
I operator-(I a){return {-a.h,-a.l};}
I operator-(I a,I b){return a+(-b);}
I operator*(I a,I b){Z p=(Z)a.l*b.l,q=(Z)a.l*b.h,r=(Z)a.h*b.l,s=(Z)a.h*b.h;return {fl(std::min({p,q,r,s}),S),ce(std::max({p,q,r,s}),S)};}
I operator/(I a,I b){assert(b.l>0||b.h<0);if(b.h<0)return (-a)/(-b);return a*I{fl((Z)S*S,b.h),ce((Z)S*S,b.l)};}
I ab(I a){return {a.l<=0&&a.h>=0?0:std::min(std::abs(a.l),std::abs(a.h)),std::max(std::abs(a.l),std::abs(a.h))};}
I sq(I a){a=ab(a);return a*a;}
struct V{I x,y;}; V operator-(V a,V b){return {a.x-b.x,a.y-b.y};}V operator-(V a){return {-a.x,-a.y};}
I det(V a,V b){return a.x*b.y-a.y*b.x;}I dot(V a,V b){return a.x*b.x+a.y*b.y;}I norm(V a){return sq(a.x)+sq(a.y);}
const I rt{866025403784LL,866025403785LL};
const I R=rat(941,1000),R2=sq(R),minarm=rat(18,100),one=rat(1),half=rat(1,2),zero=rat(0);
const V A[3]={{one,zero},{-half,rt},{-half,-rt}};
long long nodes=0;int maxdep=0;std::array<long long,5> counts{};
bool hit(V a,V b,V d,J la,J lb){I den=det(a,b);if(den.l<=0&&den.h>=0)return false;
 I t=det(d,b),s=det(d,a);if(den.h<0){den=-den;t=-t;s=-s;}
 return t.l>0&&s.l>0&&t.h<(I{la,la}*den).l&&s.h<(I{lb,lb}*den).l;
}
bool centerCross(V a,J la,V d,const V* B){I p=dot(a,d),h=det(a,d);for(J j:{1,3,6,12,18}){I step=rat(j,100);if(p.l<=step.h||p.h>=la-step.h)continue;bool plus=false,minus=false;for(int k=0;k<3;k++){I s=h+step*det(a,B[k]);plus|=s.l>0;minus|=s.h<0;}if(plus&&minus)return true;}return false;}
bool check(std::array<I,5> z,int sg,int dep){nodes++;maxdep=std::max(maxdep,dep);auto [u,v,w,y,t]=z;
 if(u.l>w.h){counts[0]++;return true;}
 if(u.l+w.l>(rat(2)*R-one).h){counts[0]++;return true;}
 if((sq(u-half)+sq(ab(v)+rt)).l>R2.h||(sq(w-half)+sq(ab(y)+rt)).l>R2.h){counts[1]++;return true;}
 I den=one+sq(t),cs=rat(sg)*(one-sq(t))/den,sn=rat(2)*t/den;
 auto rot=[&](V a){return V{cs*a.x-sn*a.y,sn*a.x+cs*a.y};};V B[3]={rot(A[0]),rot(A[1]),rot(A[2])};V d=rot({w,y})-V{u,v};
 if(norm(d).h<sq(rat(15,100)).l){counts[2]++;return true;}
 J la[3]={std::max(minarm.l,(one-R+w).l),S,S},lb[3]={std::max(minarm.l,(one-R+u).l),S,S};
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(hit(A[i],B[j],d,la[i],lb[j])){counts[3]++;return true;}
 for(int i=0;i<3;i++)if(centerCross(A[i],la[i],d,B)||centerCross(B[i],lb[i],-d,A)){counts[4]++;return true;}
 if(dep>=60){std::printf("UNRESOLVED sg=%d dep=%d\n",sg,dep);return false;}
 int j=0;J score=0;for(int i=0;i<5;i++){J s=(z[i].h-z[i].l)*(i==4?3:2);if(s>score){score=s;j=i;}}J mid=(z[j].l+z[j].h)/2;if(mid<=z[j].l||mid>=z[j].h)return false;auto zz=z;zz[j].h=mid;z[j].l=mid;return check(zz,sg,dep+1)&&check(z,sg,dep+1);
}
int main(){assert((Z)rt.l*rt.l< (Z)3*S*S/4 && (Z)rt.h*rt.h>(Z)3*S*S/4);std::array<I,5> z={I{rat(13,100).l,rat(441,1000).h},I{rat(-75,1000).l,rat(75,1000).h},I{rat(13,100).l,rat(76,100).h},I{rat(-75,1000).l,rat(75,1000).h},I{0,S}};for(int sg:{1,-1}){nodes=0;maxdep=0;counts={};bool ok=check(z,sg,0);std::printf("sg=%d ok=%d nodes=%lld depth=%d leaves:",sg,ok,nodes,maxdep);for(auto x:counts)std::printf(" %lld",x);puts("");if(!ok)return 1;}}
```

Rerun on 2026-12-12 with undefined-behavior sanitizer:

    sg=1 ok=1 nodes=75303 depth=26 leaves: 2545 4454 4013 16519 10121
    sg=-1 ok=1 nodes=27881 depth=24 leaves: 915 1694 0 6703 4629

All boxes were discharged by one of the five certified tests. Total visited nodes 103184, total leaves 51593. No unresolved box, assertion failure, or sanitizer error. All analytic rational constant comparisons in §§2–2.2 were also rerun with exact rational arithmetic. The geometric lemma follows by the covering property of each binary split and the verified rejection predicates. This is a relatively small continuous-parameter certificate, rather than a classification of tens of thousands of exterior matchings; it is nevertheless computer-assisted, and should be described as such.

## 4. Application

The decagon fits a disk of radius strictly less than 941/1000 in normalized hexagon-side units. Both R7 §4.2 and §4.3 force the forbidden pair of tripods. Section 2 rules them out, including reflections. With R7's W=0 exclusion and R5 CLASS3, this proves, subject to the pinned paper inputs,

    d(6,10)>=5.

The construction upper bound 8 is inherited; no new upper construction is asserted. This is not a new exact minimum.

## 5. Other interrupted work: evidence and boundaries

The preceding session also reported:
- An octagon supporting-half-plane placement of disjoint tripods, showing that a naive transfer of the decagon circumdisk argument is not warranted. A rigorous check of the specific configuration is given below.
- The corresponding heptagon interval search did not finish. No exclusion from that search.
- The square/octagon connected W=2 endpoint analysis with reflections and the group/area argument for the preserving four-dimensional quotient were reported before interruption. Their substantive proof arguments have now been reconstructed in §7. The remaining reflecting infinite-linear-group annular class is unresolved. In particular the two-dimensional norm obstruction is not applied merely because a four-dimensional quotient splits.
- No complete W=0,2,4,6,8 exclusion for square/octagon, no new exact minimum, no full four-piece exclusion for another pair is certified here.

### 5.1 Exact octagon tripod counterexample (to the geometric-only generalization)

Normalize the hexagon side to 1 and choose centers c=(91/200,39/500), -c. Take the first tripod directions (1,0),(-1/2,h),(-1/2,-h), lengths (1/2,1,1), and take the negative of the first tripod for the second. Each lies strictly in its respective x-halfplane, except that its two unit arms reach x=-9/200 (first) or +9/200 (second); disjointness can be checked as follows. Only the two unit arms of each tripod can enter the other's halfplane. At x in [-9/200,9/200] the first upper and lower arm ordinates are v+sqrt(3)(u-x) and v-sqrt(3)(u-x), respectively; the second upper and lower are -v+sqrt(3)(u+x) and -v-sqrt(3)(u+x). Equal upper ordinates would require x=v/sqrt(3), and equal lower ordinates x=-v/sqrt(3). Since v^2>3*(9/200)^2, these equalities lie outside the overlapping x-range. Upper versus lower cannot meet there because sqrt(3)*2u>2v. The two short arms lie outside that overlap. Thus the tripods are disjoint, including their closed arms.

For the equal-area octagon let its outward normals be the quarter-octant directions rotated through angle theta=2 arctan(2417/10000). Its apothem squared is 3sqrt(6)(2+sqrt(2))/32. All six endpoints have support projections strictly less than the apothem in absolute value: by central symmetry only three first-tripod endpoints and four normals are needed. Substituting rational half-angle cosine and sine and the radical enclosures h in [866025403784,866025403785]/10^12 and sqrt(2)/2 in [707106781186,707106781187]/10^12 gives the following outward upper bounds (rows for four normals, columns for three endpoints):

    885203 391122 399939
    366583 884937 763974
    366777 860368 680484
    885284 331807 198376

in units 10^-6. Each is less than 8854/10000, which is itself less than the apothem, using sqrt(6)>2449489/10^6 and sqrt(2)>1414213/10^6. These bounds were obtained with exact rational endpoint interval products in the preceding session. The centers are convex combinations of their three endpoints, so the entire tripods lie inside the octagon. This is only a geometric pair of disjoint tripods, not a dissection or a realization of all PARHEX return/owner conditions. It specifically prevents concluding a hexagon/octagon exclusion solely from the decagon geometric lemma.

## 6. Classification ledger

The recovered certified exclusion set is EX08={(6,10)}. Relative to R7 C16,

    D4 subset C15
       = {(3,n):4<=n<=9}
         union {(4,5),(4,6),(4,7),(4,8),(4,10)}
         union {(5,6),(5,10)}
         union {(6,7),(6,8)}.

There are 15 candidates including Dudeney, 14 unresolved. A110000/A110312 receive no new numerical lower bound in this recovered proof. The (6,10) lower bound changes from 4 to 5. The exact construction R1 upper witnesses for (3,6),(4,6),(4,12) supplement R6 UP8; ranges [4,5],[4,5],[5,6],[4,5] respectively remain. No new minimum.

Octagon W ledger: W=0 retain R7 mixed-axis residual; W=2 retain the R7 disconnected reflecting-square-subgroup residual; the connected residual is now reduced by §7 to a reflecting annulus with infinite relative linear group; W=4,6,8 retain prior constraints. No falsely completed octagon proof. No Lean verification or independent audit of the pinned paper inputs. Only ROUND-08.md is added to the lower-bound branch. Earlier rounds, the construction branch and Context are unchanged.

## 7. Reconstructed square/octagon W=2 results (2026-12-12 JST)

This section restores the definite octagon conclusions reported during the interrupted research session. The local endpoint-path table was recovered from the earlier computation; the mathematical proofs below were reconstructed and checked against the fixed R1/R2/R7 interface. They are paper proofs, not an independent referee audit. The previous tentative statement in §5 has been superseded. We do not pretend to restore an uncommitted manuscript verbatim.

**O2-RANK:** connected W=2 implies beta_tot=1.

**O2-MB:** a connected W=2 Mobius complement is impossible, with all reflection signs allowed.

**O2-P:** connected W=2 with all exterior returns preserving is impossible, including the remaining R7 four-dimensional Hermitian case and the possibility that original owner motions include reflections.

**O2-FIN:** connected W=2 with reflecting exterior returns and finite actual relative linear group is impossible.

These are actual subclass exclusions. The remaining connected W=2 case has one annulus, a reflecting exterior return, and an infinite relative linear group. The disconnected W=2 residual from R7 §10.1 is not closed. W=0,4,6,8 are not closed. The exact value d(4,8)=5 is NOT asserted.

### 7.1 Endpoint paths: exclude beta_tot=2, including reflections

Start from R6 §5.4/R7 §10.2: W_square=2, W_octagon=0, two distinct split square sides with one unit cross interval and one residual of length a-1 on each, a=sqrt(2(1+sqrt(2))). The residuals pair to each other, and the two complete square sides pair to each other. Each refined square flat has a cross flag. There are no tip-free components. The only possible numbers of tip groups are 2 or3, since sum chi=1, beta_tot<=2, and the single disk case is excluded by DFA_min.

Write t=2i for octagon tips, v for square tips, r=(i+v)/2. The inherited OCT equations give sum r=4 and w=r mod 2. Every complement must have a square vertex: one without would have w=0, v=0, so i is divisible by four and positive, meaning that it contains all eight octagon tips; this contradicts the two actual cross edges. No tip-free complement exists.

Remove the two cross pairs temporarily. Keep the links between the six square vertices contributed by the two square internal pairs. Each vertex has degree two counting also its missing cross flags (a loop contributes two to degree), so this graph consists of two open paths with two cross flags each, possibly some closed circuits. An isolated vertex with two missing flags counts as an open path. An open path belongs to a mixed actual endpoint circuit when the cross links and octagon paths are restored. It has at least one octagon tip in its actual complement. Closed square circuits are not equated with one another even if eventually in the same nondisk.

Here is the entire small local path table, extending R7's two-preserving-pair table to all signs. Label square vertices 0,1,2,3 in cyclic order. The split sides are 0 and j, j=1 (adjacent) or2 (opposite). Place one refined flat on each. In a split side the unit occurrence is first (f) or last (l). For the residual pair and full-side pair, respectively, R means reverse the directed endpoint order (orientation-preserving return), S means same order (reflection). In the table only open paths' counts (v,w) are recorded, because closed circuits cannot reduce either count. The two entries in each cell are the two open paths, not asserted to be separate complements.

    split sides    unit positions       RR             RS             SR             SS
    opposite       ff or ll           21,21          20,22          02,40          02,20
    opposite       fl or lf           02,40          02,40          21,21          21,21
    adjacent       ff or ll           11,21          11,31          02,30          02,40
    adjacent       fl                 02,20          02,30          12,20          12,30
    adjacent       lf                 02,10          02,10          10,22          10,32

Here e.g. 21 denotes (v,w)=(2,1), not the integer twenty-one. To derive any cell, take the four cyclic side vertex lists, insert F=4 and G=5 in the two specified lists, and select unit and residual intervals in the specified positions. Join the two ends of the residuals in reverse or same order as indicated, then do the same for the two full sides. Read the connected components which contain any of the four missing flags. For instance adjacent ff, RS: residual F--1 pairs to G--2 in reverse, giving F~2,1~G; the full intervals 2--3,3--0 pair in same order giving 2~3,3~0. Thus the two open paths have vertices (1,G) and (0,2,3,F), i.e. counts 11,31. This derives the table from two simple endpoint rules. A short reproducible check (32 local cases, no original-piece or octagon matching enumeration) follows.

```python
from itertools import product
def paths(j,f,g,r,h):
    sides=[[0,1],[1,2],[2,3],[3,0]]
    sides[0].insert(1,4)
    sides[j].insert(1,5)
    a,b=sides[0],sides[j]
    cross=[a[f:f+2],b[g:g+2]]
    residual=[a[1-f:3-f],b[1-g:3-g]]
    full=[x for k,x in enumerate(sides) if k not in (0,j)]
    par=list(range(6))
    def root(a):
        while par[a]!=a: a=par[a]
        return a
    for pair,bit in [(residual,r),(full,h)]:
        for a,b in zip(pair[0],pair[1][::(1 if bit else -1)]):
            par[root(a)]=root(b)
    groups={}
    for v in range(6):groups.setdefault(root(v),[]).append(v)
    opens=[]
    for C in groups.values():
        flags=sum(v in C for e in cross for v in e)
        if flags:
            assert flags==2
            opens.append((sum(v<4 for v in C),sum(v>=4 for v in C)))
    assert len(opens)==2
    return tuple(sorted(opens))

# Check that the obstruction covers every one of the 32 local square cases.
# No assignment of octagon pairs or complement identifications is assumed.
for j in (1,2):
    for f,g,r,h in product((0,1),repeat=4):
        P=paths(j,f,g,r,h)
        if all(w==1 for v,w in P):
            assert max(v for v,w in P)>=2
```

If beta_tot=2, g0=3, hence the positive r partition is (2,1,1); the two r=1 components each have one flat. They must contain the two different open square paths, because each flat has a crossing flag. Each such path must have v<=1, since r=1 means i+v=2 and at least one octagon tip occurs there, i>0. The table shows that whenever the two flats lie on different paths, at least one of the paths has at least two square tips. Adding closed circuits only increases its tip count. Contradiction. This proof makes no assumption about the octagon return signs, the two cross signs, or how the closed square circuits are grouped into complements.

Thus beta_tot=1; the complements consist of one disk and one annulus or one Mobius band. This establishes O2-RANK. The conclusion beta_tot=1 holds in every connected W=2 case, not just the all-preserving cases.

### 7.2 Mobius band: finite linear group and DFA

Let F be the rank-three free owner-loop group, image of pi_1(X) under the R1 surjection. Let L be the image of the exterior neighborhood loop group in F, based in N (connected). With beta_tot=1 a Mobius core word b gives F=<L,b> by GENRANK and the surface gluing presentation. All boundary words of the disk complement map trivially. The Mobius boundary maps to a conjugate of b^2 or its inverse.

The ordinary integral abelianized boundary relation for N gives 2[b] in 2 im(L -> F^ab). For orientable N the signed boundary sum is zero; for nonorientable N that sum is twice the sum of its reversing generators, which belong to L, by the usual surface presentation. Thus torsion-freeness of F^ab=Z^3 implies [b] belongs to im(L). Since L and b generate F, im(L)=Z^3. In particular L contains a reversing word, because b is reversing and the orientation character factors through integral abelianization modulo 2.

After aligning a cross return, the visible linear image of L is finite, contained in the rational-angle dihedral group of the eighth roots (K_8=Q(sqrt(2)) in real matrix entries). Let G be the actual linear image of F. It contains a reflection; write A for its orientation-preserving subgroup. All elements of A are rotations, so A is abelian; since it has index two in a finitely generated group it is finitely generated. Any reflection in G has square identity, so G is the semidirect product A by a group of order two acting on A by inversion.

If A were infinite, its torsion-free quotient would have positive free rank. Project G onto the mod-two quotient of this free abelian quotient of A, sending the chosen reflection to zero; inversion is identity modulo two, so this is an ordinary nonzero abelian quotient of G. Every finite subgroup has zero rotation projection there if restricted to rotations. More precisely use the homomorphism from A onto its free quotient mod two: the rotation part of a finite subgroup vanishes, but its possible reversing element could have a nonzero rotation projection depending on the chosen reflection. Choose the splitting reflection in the visible subgroup image(L), which exists by the preceding orientation argument. Then the ENTIRE image(L) maps to zero, since the product of any reversing element there with this splitting reflection is a finite-order rotation. This contradicts surjectivity of L onto F^ab and hence onto every abelian quotient of G. Therefore A and G are finite.

Their rotation matrices have roots-of-unity coefficients; a visible reflection fixes the remaining axis. All owner matrices, after the cross gauge, belong to a totally real cyclotomic extension of K_8. But the square-side scale a^2=2(1+sqrt(2)) has a negative real conjugate, so a is not in any such field. R2 DFA_ext applies to the disk and Mobius band. Contradiction, proving O2-MB.

This rank-three argument uses the actual finite exterior subgroup and does not incorrectly identify a general rank-three mixed linear image with an infinite dihedral group of cyclic rotation subgroup.

### 7.3 The all-preserving annulus: eliminate the invisible linear freedom

Assume every exterior return preserves orientation. In particular both square same-cap pairs reverse directed endpoint order. R7 §10.2 then leaves exactly the adjacent split-side profile:

    disk: two octagon tips, one square tip, one square flat, p=q=1;
    annulus: six octagon tips, three square tips, one square flat, p=q=5;
    one annulus boundary is a singleton square tip with nonidentity quarter-turn
    linear holonomy, the other is a mixed circuit with nonidentity holonomy.

The exterior Hermitian quotient has complex dimension four. We do not use its splitting to assert that an arbitrary two-dimensional subplane splits. Instead we first constrain the actual relative linear group, then use formal area assignments and a definite conjugate of their two-scale form.

The exterior subgroup L has finite rotation image, since all directions are multiples of pi/4 in the aligned frames. The owner-loop group F is generated by L and one additional word h from the annulus connector. There are two cases according to the orientation character of the actual X (equivalently the determinant character of the owner-loop representation, by R1).

**Case A: X orientable.** All owner-loop matrices are rotations. We show that L has full rational abelianization rank in F. Suppose not. Take a nonzero alpha in H^1(F;Q) annihilating im(L -> F^ab). The pullback of alpha to H^1(X;Q) is nonzero because pi_1(X) maps onto F. It restricts to zero on N. Cutting the closed orientable X along the annulus core and discarding the disk complement gives connected N. The annulus core c is therefore nonseparating. By the relative cohomology exact sequence and excision, the kernel of restriction H^1(X;Q)->H^1(N;Q) is spanned by PD[c]: the disk contributes no H^1 relative to its boundary, while the annulus contributes one. Hence the pullback of alpha is a nonzero multiple of PD[c].

For every gamma in H^1(F;Q), the cup product of the pullbacks of alpha and gamma is zero, because H^2(F;Q)=0 (the owner graph is a graph). Pairing with the fundamental class of X yields gamma(c)=0. Thus the image of c in F^ab=Z^3 is zero. But all relative linear matrices are rotations and the linear representation factors through F^ab. The annulus core has the same linear holonomy as its boundary up to conjugacy/inversion; its nonidentity quarter-turn contradicts the zero image. Therefore L has full rational rank. Its exponent lattice has finite index, and R2 §2.3 now forces all relative rotation angles to be rational multiples of 2pi. Their matrix entries belong to a totally real cyclotomic extension of K_8. In this orientable case DFA_ext already proves impossibility.

**Case B: X nonorientable.** The visible L preserves orientation, while F is generated by L,h; since the determinant character on F is nontrivial, h must reverse. Its linear part is a reflection, and conjugating any rotation by it inverts the rotation. The linear group is therefore generated by a finite rotation group (the visible image of L) and one reflection. It is finite, but its reflection axis may be unknown and need not be in a totally real algebraic field in the *aligned cap frames*. Do not assert DFA_ext in those frames.

Instead rotate the common two-cap frame so that the linear reflection of h is ordinary complex conjugation. This changes no lengths or orientation signs. All relative linear matrices now have entries in a totally real cyclotomic field K containing K_8: the rotations are unaffected by conjugating by a common rotation, and every reflection is one of them times conjugation. The standard reference tangent vectors in the original aligned frame have coordinates in K_8. In the new frame the actual tangent vectors are those reference vectors multiplied by the same unknown unit complex scalar omega. We keep that scalar in the scale variables, not in the fixed matrix field. No unknown bilinear subdivision fraction is being suppressed.

### 7.4 Definite conjugate of the two-scale area form

Work in Case B. The following argument also works in Case A after the field restriction, although DFA_ext there is simpler.

The W=2 scalar side pattern is exact: octagon intervals and the two cross intervals have length 1; complete square intervals have length a; residual square intervals have length a-1. In place of these lengths use *complex* coefficients X, Y, and Y-X, respectively, multiplying the corresponding original reference directed unit tangents. The original aligned tangents have coordinates in K_8. Every paired exterior vector equation holds for these assignments, because all exterior returns preserve and the paired opposite tangent relation therefore commutes with complex scalar multiplication; paired coefficients agree. The cap closure equations hold: the two intervals on a split square side have sum Y times its tangent, and every complete side has the appropriate common scale. The actual rotated geometry corresponds to X=omega, Y=a omega with |omega|=1. Arbitrary formal assignments need not be collinear on each square side; we retain their actual ordered area correction. This is why the argument does not assume unproved simultaneous linearization of angle and fraction variables.

Set unknown origins for the cap vertex chains, and unknown translations for the actual fixed-linear-part owner isometries. All actual endpoint equations for the finite return words are homogeneous K-linear equations in these real unknowns and Re X, Im X, Re Y, Im Y. Indeed the endpoint coordinates are linear sums of the reference tangents times the designated complex coefficients, and evaluating a word with fixed matrices is linear in its translation vectors. Even if a word contains conjugation, this is real-linear over K. The actual rotated geometry is a solution with nonzero scale vector, so the projection of the solution space onto its four real scale coordinates is a nonzero K-linear subspace (Gaussian elimination/base extension). In particular it contains a nonzero K-valued vector.

R2 §2.2 HD for one annulus and disks applies to every formal solution of these endpoint equations. The disk words are trivial; the two annulus boundary words are conjugate inverses with the orientation sign accounted for, and each has its formal fixed point from the endpoint equations. Their signed height displacements cancel. Thus the total directed double cap area must vanish. This assertion concerns formal polygonal vertex chains; it does not require them to be embedded or collinear on a full side.

Calculate the area polynomial by replacing the two split square side chains by their chords. Their two interval coefficients are X,Y-X, or the reverse. The chord cap areas are 4(1+sqrt(2))|X|^2-2|Y|^2, with positive octagon and negative square orientation. On each split side the extra ordered determinant is plus or minus Im(conjugate(X)Y) (the other term from conjugate(X)X is real). There are precisely two split sides. Consequently the exact formal area identity is

    Q(X,Y)=4(1+sqrt(2))|X|^2-2|Y|^2+D Im(conjugate(X)Y)=0,
    D an integer with |D|<=2.                         (O2-SCALE)

This is the same within-side area expansion as R6 §5.5, here obtained directly without choosing a minimal support. No determinant or norm statement is made about the full four-dimensional Hermitian quotient.

Take the nonzero K-valued scale vector supplied by the linear solution space. Apply a real embedding sigma of K extending sqrt(2)->-sqrt(2); it exists because K is a totally real cyclotomic extension. The coefficients of Q have that same embedding. Since all real coordinates remain real and sigma is injective, the transformed vector is nonzero. But the transformed Hermitian two-variable form is negative definite: its first diagonal entry 4(1-sqrt(2))<0, second -2<0, and determinant

    8(sqrt(2)-1)-D^2/4 >= 8(sqrt(2)-1)-1 >0.

Therefore the transformed Q cannot vanish on this vector. Contradiction. This proves O2-P in the nonorientable actual owner-system case as well. The argument explicitly allows the original owner motions to include reflections although the visible exterior system preserves.

### 7.5 Reflecting returns: exact scope of the remaining case

By O2-RANK and O2-MB, only a disk and an annulus remain in connected W=2. If the actual relative linear group G is finite and there is a reflecting exterior return, one such visible reflection is in K_8 after alignment. Every element of G is a finite-order rotation or a rotation times that reflection. Thus all its entries lie in a totally real cyclotomic field extending K_8. R2 DFA_ext immediately excludes by the negative conjugate of a^2. This proves O2-FIN.

If G is infinite, the previous finite-field conclusion is not automatic. GENRANK gives G=<image(L),A_h>, with finite visible image(L). Since it has a visible reflection, we may multiply a reversing extra generator by that reflection, so it suffices to consider one additional rotation. The rotation subgroup then is generated by the finite visible rotations and this additional rotation. Its unknown angle is not necessarily rational. No proof of impossibility of this class has been completed. We do not apply O2-SCALE in this remaining reflecting exterior system without a justified replacement of its paired complex-coefficient rule.

### 7.6 Recovered status ledger

The definite new octagon subgroup exclusions originally reported before interruption are now represented by §§7.1–7.5 with actual proofs. Relative to the earlier recovered §6:

    W=0: mixed-axis residual from R7 remains.
    W=2, N disconnected:
        R6 square-flat-only case excluded.
        R7 octagon-flat-only case still requires a reflecting square cap subgroup.
    W=2, N connected:
        beta=2 excluded by O2-RANK.
        beta=1 Mobius excluded by O2-MB.
        beta=1 annulus, all preserving exterior returns excluded by O2-P.
        beta=1 annulus, reflecting exterior and finite G excluded by O2-FIN.
        beta=1 annulus, reflecting exterior and infinite G remains.
    W=4,6,8: prior residuals remain.

EX08={(6,10)} and C15 remain unchanged; no new numerical A110000/A110312 improvement or exact minimum follows from these octagon subclass exclusions. The independent exact octagon upper witness UP8 remains valid, so the range is still [4,5].

The other incomplete heptagon search was genuinely unfinished before the interruption, not a completed proof that was lost. Its available interval-search records time out, and no exclusion is asserted. The exact octagon tripod counterexample and the decagon interval certificate remain preserved in §§2–5.1. No construction branch, older round, or Context file is changed. The new proof arguments in §7 are independently checkable on paper from the specified inherited interface, but have not undergone an independent referee or Lean verification.
