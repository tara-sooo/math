# Follow-up: eliminate internal metric rows by reachability and strict Hall cuts

2026-12-05 JST. Continuation of NEW-PROOFS.md §A in the independent audit branch, parent 05e2d585d26d4c746c8624228c409a29d76081c2. This is a paper theorem, not a new replay or Lean evaluation.

## 1. Exact elimination theorem

Retain R3/R5's paired signed row incidences and positive metric. Exterior row demands b_i are B=2/3^(1/4) for the three T rows and 1 for the four S rows; all exterior leaves have sign +. Internal run rows have zero demand and both signs. For each actual paired column (a,b) of signed literals, put directed arcs a→bar b and b→bar a with multiplicities. As in NEW-PROOFS.md, a positive length solution is equivalent to a flow strictly positive on all directed arcs with divergence d(i,+)=b_i, d(i,-)=-b_i, and zero on internal literals. The involution (u→v)↦(bar v→bar u) preserves demands under reversal, and averaging any positive flow with its mate gives equal paired-arc values. Loops and parallel arcs are included.

Let P be the seven positive exterior literals (sources: no incoming arcs), N their negative copies (sinks: no outgoing arcs). Internal literals all have zero divergence. Define relation i~j iff there is a directed path from (i,+) to (j,-). The relation is symmetric by reversing and complementing the path. It permits i=j. It can be computed by ordinary reachability, eliminating all internal row variables.

**Exact criterion.** Positive metric holds if and only if BOTH:

(A) Every directed arc lies on a directed cycle (a loop is a cycle) OR on a directed path from some exterior source to an exterior sink.

(B) For every subset U of the seven source row indices, with neighbor set N(U)={j: i~j for some i∈U},

    b(U) ≤ b(N(U)),

and equality is allowed only if no row outside U has a reachable sink in N(U).

This is an exact Hall-type reduction including the strict positivity of every pair length, not just a necessary weak matching test. It requires no enumeration of internal-literal closed subsets, ternary coefficients, or lengths. It applies also with more than two zero-demand rows.

Proof of necessity of A: any finite nonnegative flow with these divergences decomposes into source-sink paths and directed cycles, by the elementary finite flow-decomposition argument (subtract a minimum edge value along each path/cycle, eliminating an edge or exhausting source/sink supply). Every positive arc must occur in at least one such path or cycle. Sources and sinks cannot be in cycles.

For B, a positive flow can first reserve a small positive amount along one chosen path for each reachable ordered pair (i,j). There are finitely many such paths; choose all reserved amounts small enough that residual arc flows and residual source/sink supplies remain nonnegative. Subtract these path flows and decompose the residual. The path components give a transportation matrix X with row sums b_i and column sums b_j, supported exactly on the reachability relation and STRICTLY POSITIVE on every allowed entry (the reserved flows). The sum of its U rows goes entirely into N(U), proving the inequality; positive crossing entries from outside U to N(U) force strictness.

Conversely a transportation matrix X with the stated sums and strictly positive on every allowed entry exists precisely under B. For ordinary nonnegative transport the subset condition is the standard max-flow/min-cut theorem on a bipartite network. To obtain strict positivity, subtract ε>0 on every allowed entry: the new source/sink demands are reduced by ε times their respective incident entry counts. For a subset U the Hall slack decreases by ε times the number of allowed entries from outside U to N(U). If the original slack is zero, this number is zero by B. All strictly positive original slacks remain nonnegative for sufficiently small ε, as do the residual individual demands. Apply the nonnegative transportation theorem and restore ε. Empty U and isolated rows with positive demand are correctly treated by the same condition.

For every noncyclic arc, A supplies a source-sink path containing that arc. Choose one such path per noncyclic arc, and at least one path for each reachable ordered pair. Distribute X_ij positively among the finitely many chosen paths from i to j. Then every noncyclic arc has positive flow. For each remaining cyclic arc add a positive cycle flow around a cycle containing it. These additions have zero divergence. The resulting flow is positive on all arcs with correct demands. Average with the complement-reversal involution and recover the positive pair lengths. No rounding or genericity is used.

## 2. Explicit closed sets from failure of either condition

This gives direct closed-set witnesses, rather than another enumeration of dual hints.

If A fails at arc u→v, the arc is not on a cycle, so u is not reachable from v. If v cannot reach a sink, take the forward reachable set of v (including v). It is forward-closed, contains no source (v has incoming arc, and sources have no incoming arcs) or sink, and does not contain u. Hence it has zero demand and the arc enters it. This is the strict zero-demand cut obstruction from NEW-PROOFS.md.

Otherwise v reaches a sink, so u cannot be reachable from any source (or there would be a source-sink walk through the arc; because the arc is not in a cycle one can remove loops without removing that arc). Let B_0 be the backward reachable set of u including u. This set contains no source or sink (u has outgoing arc and sinks have no outgoing arcs), and excludes v. Its complement is forward-closed, has demand zero (total divergence zero), and receives the arc u→v. Again a strict zero-demand obstruction.

If B fails for U, take the forward reachable set of U in the literal graph. Its source vertices are exactly U, and its sinks are N(U), since no exterior source can be entered. Its divergence sum is b(U)-b(N(U)). If positive, this is an immediate forbidden closed set. If zero but some outside source reaches a sink in N(U), that path enters the closed set from outside; strict positivity makes zero demand impossible. Thus the two conditions not only test feasibility but give explicit cut witnesses of the prior form.

For a fixed pairing, the internal geometry is now represented by a reachability relation on seven rows and the arc-coverage test. No claim that the reachability relation alone detects all strictly positive metric failures without A.

## 3. Analytic consequences independent of the finite enumeration

Let t(U),s(U) count triangle/square source rows in U and t(N),s(N) the respective reachable sink counts. For every feasible pairing,

    (t(U)-t(N)) B + s(U)-s(N) ≤ 0.

Equality requires separately equal T counts and equal S counts, by irrationality of B, and no external incoming reachability. Since 3/2<B<2:
- a deficit of one T sink compared with T sources requires at least two excess S sinks;
- a deficit of two T sinks requires at least four excess S sinks (there are at most four);
- a deficit of three T sinks is impossible even with all four S sinks.

In particular all three T sources cannot reach only S sinks. At least one effective T-to-T reachable pair exists, possibly a path through internal run rows and not necessarily a same-side actual leaf pairing (Half does not follow from this assertion). This is a direct Hall cut whenever all effective T-to-T paths are absent.

Consider the undirected effective exterior-row graph, with an edge i--j iff i~j and loops allowed. It must contain a nonbipartite connected component containing an odd number of T rows. Indeed for each bipartite component without loops with bipartition (A,B_0), every allowed transportation entry goes across the bipartition. All outgoing demand on A equals incoming demand on B_0 and vice versa, since the component is isolated. Irrationality of B forces equal numbers of T rows in its two parts, hence an even number of T rows in each bipartite component. The total number of T rows is three, so an odd-T component must be nonbipartite. This means it has a loop or odd cycle. In the absence of such a component, a bipartition with unequal T or S counts gives an explicit deficient Hall set (one of the two parts of an imbalanced component).

### Connection to actual directions (no additional enumeration)

Use a real R5 finite witness if available. Gauge S by g_0^(-1) as in FOLLOWUP-2026-12-05-GROUP.md. Let ρ(g)=det(A_g) A_g, where A_g is the orthogonal linear part. This is a group representation and transports the positive boundary tangent along a congruence (because a reflection reverses boundary traversal). A whole shared arc overlap reverses the positive endpoint chord direction; this holds also for nonlinear intermediate arcs since their actual endpoints are reversed and distinct. Each alternating leaf path starts and ends with a congruence and has one fewer overlap step. If its terminal placements are the same, it has an even number of congruences; otherwise an odd number. Consequently if w_e is the positive-boundary unit vector of a straight leaf multiplied by +1 on T and -1 on S, then paired leaves satisfy

    w_(e') = -ρ(g) w_e  for some g∈G.

Internal run row signs choose the two banks' opposite directions. With a unit representative w_r for every row, the directed literal (r,s) corresponds to s w_r (any global reversal of an internal run convention can be absorbed in w_r). Each double-cover arc a→bar b therefore joins two rays in the same ρ(G)-orbit. A reachable effective exterior pair i~j implies w_i and -w_j are in the same orbit. Following an odd cycle (or a loop) in an odd-T component, and a path to/from any T row in it, yields w_i and -w_i in the same orbit for a T side. Equivalently H contains a half-turn or a reflection fixing that side direction. This reproduces the R5 §8 necessary direction condition from metric reachability. It does not force absolute rational angles, an Anchor, or the required pass directions.

Thus the new flow result identifies the exact direct target: construct, from the actual geometry of any putative missing-event diagram, either an arc outside all source-sink paths and cycles or a Hall-deficient (including strict-equality-crossing) subset of seven exterior rows. The count inequalities and the odd-component argument do this for specific structural failures, but do not yet prove that every remaining diagram has one of them. For example an unsigned row graph on three T rows forming a triangle admits positive equal B/2 flows and has the required odd cycle; metric/oddness alone does not exclude it. The geometric endpoint and angle constraints must be exploited to close that remaining step. R5 §10's metric-only counterexamples likewise are not actual dissections.

## 4. Status

This result is analytic and exact for the signed metric subsystem. It can replace the inner maximum-flow computation or ternary-dual lookup with a seven-exterior-row reachability/Hall argument, with the separate arc-coverage condition. The outer enumeration of possible geometric covers and pairings has not been removed for the full theorem. No new code, checker replay, Lean build or formal kernel evaluation is claimed. The group results in the companion file avoid this whole metric subsystem in their stated regimes.
