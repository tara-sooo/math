# E4.2 — Exact reduced row certificate test, including up to two branch rows

Continuation of E/round-04.md; 2026-12-03 JST. Pinned inputs: round-04-synthesis.md dace6bc7dde0e4a58d646078647d4e1ee368990e, E/round-02.md 22da9535db2153e90124cb32e4fe0319893edb4a, B/round-03/README.md 59c2ce34b24dcb22da0f38c4427db08d773b4448. All paths in tara-sooo/math under research/dudeney-reflections/.

## Kernel status, now confirmed

Dedicated workflow run 46998713874, job 143885112660, head 79e788ad81640781035f6f6a69f9ae7681222831 completed successfully. Actual job logs read: Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. All 19 reports allowed; certificates_valid depends only on propext, all other 18 depend on propext, Classical.choice, Quot.sound. In particular B3LengthCertificates.lean blob 608da4dd0c69d6bf2e080f0c61360c938b2d2834 proves all_listed_matchings_rejected for all 104 listed matching records under the stated length budgets, with no sorry, native_decide or extra axioms. Prior 12 elementary lemmas also verified. This is not a kernel proof of B's skeleton/flag coverage or the upstream DissectsInto target. This supplementary commit changes no Lean file. Run: https://github.com/tara-sooo/math/actions/runs/46998713874 ; job: https://github.com/tara-sooo/math/actions/runs/46998713874/job/143885112660 .

## E4.2 theorem: reduce signed incidence cut search to 3^r 2^n cases

Assume the raw length-only matrix of B4/E2: each column has exactly two signed incidences, possibly at the same row. Boundary rows have positive right-hand side b_i and every incidence there has sign +1. Branch rows have zero right-hand side, incidences arbitrary ±1. There are n boundary rows and r branch rows. We require strict positivity x_e>0 and Ax=b. For Dudeney n=7, r<=2, m<=9. No positivity assumption for arbitrary joint normal/owner/other equations is covered.

First every boundary row must have an incident column, since b_i>0; reject otherwise. For an integer row weight y_i in {-1,0,1}, call it admissible when each coefficient c_e=sigma_e y_u+tau_e y_v<=0. The exact positive-flow criterion is:
    y dot b = 0 if all c_e=0;
    y dot b < 0 if any c_e<0.
Necessity is just y dot b = sum_e c_e x_e. Sufficiency: in E2's directed double cover let U have no outgoing arcs, and y_i=1_{(i,+) in U}-1_{(i,-) in U}. For the two arcs of a column the total outgoing-minus-incoming cut count equals c_e, even for loops or coincident incidences. Thus y is admissible, and there is incoming flow demand iff some c_e<0. All the required strict closed-outgoing cut tests follow. By E2's directed routing plus interpolation this suffices for the actual Dudeney b_i=2 or a, with zero branch supplies. Alternatively the finite real-capacity flow theorem with a sufficiently small positive lower bound gives the general real-supply version. For clarity the reverse correspondence also holds: for an admissible y choose U containing only (i,+) for y_i=1 and (i,-) for y_i=-1. If an arc source belongs to U, admissibility forces its destination to belong to U. Hence no outgoing arcs. This proves exact equivalence with the double-cover cut test, not only a necessary screening heuristic.

Now fix branch weights z in {-1,0,1}^r and a set P of boundary rows on which y_i=+1. Any branch-branch column with positive coefficient makes this choice inadmissible. A boundary-boundary column requires P to be independent (including loops), and every boundary neighbor of P must be negative. A column from boundary row i to branch j with sign tau at j requires y_i<=-tau z_j. A value tau z_j=+1 forces i negative; a value 0 forbids i positive; a value -1 imposes no further constraint. Take Q=N_boundary(P) union all boundary rows forced negative by branch columns. Reject the choice as inadmissible if P and Q overlap or any other constraint above fails. Otherwise set y*=+1 on P, -1 on Q, 0 on remaining boundary rows, and z on branches. It is admissible. Every admissible y with those same z and P is obtained from y* by assigning additional boundary rows weight -1. The branch RHS values are zero, and boundary RHS values strictly positive, so such an extra assignment strictly decreases y dot b. Further, any extra negative boundary row i has at least one incident column. If the other endpoint is a boundary row in P, i would already belong to Q; if the other endpoint is a branch with its signed weight +1, i would again be in Q. Thus that column has strictly negative coefficient in y (including if both incidences are at i). Consequently if y* passes its strict/equality test then every extra-negative y passes automatically, since y dot b<y* dot b<=0 and some coefficient is negative. This also handles the delicate all-zero-coefficient equality condition: it cannot occur for an extra-negative choice. No assumption of nonzero branch weights or connectedness. Hence it suffices to check ONLY y* for each choice (z,P). The maximum number of choices is 3^r 2^n, rather than 2^{2(n+r)}. For 7 boundaries and r=0,1,2 the respective maxima are 128,384,1152, instead of 16384,65536,262144 (up to 128x, 171x, 227x reduction). This removes the signed doubled graph from the checker and gives sparse row witnesses.

Flat-free r=0 specialization: for every independent P, require b(P)=b(N(P)) if every edge incident to N(P) connects to P, otherwise b(P)<b(N(P)). Direct proof of necessity counts the positive lengths once at each end, with loops twice. Sufficiency is the general proof above. This explains the three local contradictions in E4.1 as budget dominance inequalities. For B's future finite necessary models involving partial side matching, retain actual signed incidence columns with the correct branch signs; do not apply the all-positive specialization there.

The sign-stability theorem of E2 is still applicable to this raw incidence problem only: with three b_i=2, four b_i=a, zero other RHS, y dot b=2p+a q, |p|<=3, |q|<=4. Thus one may decide using integer supplies [8,8,8,5,5,5,5,0,...] at a=5/4. Unlike E4.1's 104 direct certificates, the general exact equivalence uses E2's interval/sign condition (or exact actual supplies), not only 1<a<2. Additional angle/owner/closure equations require separate proof; no geometry is rationalized.

## Exact regression

row_certificate_checks.js is a dependency-free executable (node row_certificate_checks.js). It enumerates all 10,395 perfect pairings of the 12 exterior occurrences of each B3 layout, grouping by unordered row-incidence multiset; these are ALL abstract pairings, not physical endpoint survivors. For each of 440 layout I and 618 layout II distinct row matrices, compared the compressed row test against the original exhaustive double-cover closed-outgoing-cut test. Also tested 320 deterministic synthetic signed matrices with 7 positive boundary and 1 or 2 zero branch rows. All comparisons agreed, using integer arithmetic. Result:
{
  "fixed": [
    {
      "layout": 1,
      "matchings": 10395,
      "rowGraphs": 440,
      "positiveRowGraphs": 63,
      "positiveMatchings": 1458,
      "localChecks": 3223,
      "doubleChecks": 136167
    },
    {
      "layout": 2,
      "matchings": 10395,
      "rowGraphs": 618,
      "positiveRowGraphs": 70,
      "positiveMatchings": 1101,
      "localChecks": 4637,
      "doubleChecks": 174256
    }
  ],
  "signed": {
    "cases": 320,
    "positive": 9,
    "localChecks": 4701,
    "doubleChecks": 106121
  }
}
Counts of positive raw length matchings are not physical solutions; in particular none of B3's 104 endpoint-surviving pairings is positive. The general theorem is proved above; this regression is not its proof or a new exhaustive dissection enumeration. General reduced checker has not been formalized in Lean in this round.

## Integration / remaining obligations

Re-use the three explicit local certificates for B3 and the reduced general signed test for B's future graphs. The kernel-checked 104 rejection theorem assumes supplied pairings and explicit budgets. The actual forest-to-core and exhaustive generation coverage, all other forest families, proof of G1/support-moment for actual interval incidence (elementary finite-sum lemma verified but not full bridge), area/upper witness, infimum, no-flip formalization and reflection-inclusive lower bound remain open. C13/F10 applies to R!=I and the separate R=I branch remains for C/D; E3.1 for fixed actual normals must not be applied unchanged to arbitrary joint normal deformations. J1/J2 translation descent remains a paper conditional obstruction, not automatically established by the 19 Lean lemmas. No upstream source copied, no claim of literature priority or public submission.
