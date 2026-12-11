# Round 08 — Recovered hexagon/decagon terminal proof

2026-12-12 JST. The preceding Round 08 research session stopped before committing its manuscript. This is the recovered and rerun principal proof. It is not a claim that the entire interrupted manuscript has been restored.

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
- The square/octagon connected W=2 endpoint analysis with reflections, and a proposed group/area argument for the preserving four-dimensional quotient, were reported as successful before interruption. The complete proof text was not committed and has not been fully recovered or rechecked in this recovery. They are therefore provisional, not certified new exclusions in this file. In particular one must not invoke a two-dimensional norm obstruction merely from the four-dimensional quotient being split. Retain the R7 rigorous inventory until the new argument is reconstructed.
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

Octagon W ledger: W=0 retain R7 mixed-axis residual; W=2 retain R7 disconnected reflecting-square-subgroup and connected residuals, pending reconstruction of the new interrupted analysis; W=4,6,8 retain prior constraints. No falsely completed octagon proof. No Lean verification or independent audit of the pinned paper inputs. Only ROUND-08.md is added to the lower-bound branch. Earlier rounds, the construction branch and Context are unchanged.
