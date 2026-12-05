# Follow-up 02: a geometric connectivity theorem gives a direct strict Hall cut

2026-12-05 JST. Parent independent audit 30852359dcec2af95830c45a4af5f5b5496d8817.
Use FOLLOWUP-2026-12-05-FLOW.md's signed metric double-cover criterion, and the actual, enumeration-free Connected theorem in FOLLOWUP-02-CONNECTED-AND-FIELD.md. The following is a paper reduction, not a new finite execution.

## 1. Definitions

Use square side 1 and triangle side B=2/3^(1/4). Each of the seven exterior rows has only positive incidences, with demands B on three T rows and 1 on four S rows. Each internal run is a zero-demand row with two banks of opposite signs. Every matched pair of leaf incidences (a,b), using signed row literals, creates the double-cover directed arcs a→bar(b), b→bar(a). The divergence d at a positive exterior literal is its row demand, at the negative copy is its negative, and is zero internally. All positive exterior literals are sources (no arcs enter them), negative exterior literals are sinks (no arcs leave them). Arcs are strictly positive in a metric solution. The complement-reversal symmetry of the graph is exact, also for parallel arcs and loops.

Unsigned row graph: vertices are individual seven exterior rows and each internal run row, with an edge for every matched column (forgetting signs and allowing loops). The direction-group graph of the geometric proof identifies the three T rows into one group and the four S rows into one group; internal run rows remain individual. It is not necessarily true that the entire unsigned row graph is connected just because the direction-group graph is connected.

Effective exterior graph: vertices are seven exterior rows, with undirected edge i--j iff source (i,+) can reach sink (j,-) along the double-cover digraph. The reachability is symmetric by complement reversal; loops allowed. A reachability path maps to an unsigned row walk.

For a set R of vertices with no outgoing arc, strict positive metric implies d(R)<=0, and d(R)<0 if any arc enters R. This follows immediately by summing divergence: outgoing flow zero, incoming flow nonnegative and positive when an entering arc exists.

## 2. Component reduction: precise correspondence under strict metric

**Lemma.** In any strictly feasible signed metric, the connected components of the effective exterior graph are exactly the exterior-row subsets of the unsigned row graph's connected components that meet exterior rows.

Proof. Let U be the vertices of one effective component, regarded as a nonempty subset of exterior indices. Take R to be the forward reachable set from the positive literals of all rows in U (including those sources). No other source can be reached. By definition of effective components, R contains no negative exterior literal outside U. If it misses the negative literal of any row in U, then d(R)>0, because all exterior demands are strictly positive. Since R is forward-closed, that contradicts strict metric.

Thus R contains both copies of all U exterior rows and has d(R)=0. Strictness implies there is NO entering arc either. Now if any literal v lies in R, there exists a path from a positive U source to v. Reverse this path and complement every vertex, obtaining a path from bar(v) to a negative U sink. The sink lies in R, and R has no entering arcs, so every vertex on the path, in particular bar(v), lies in R. Hence R is closed under complementation. It is precisely a union of complete rows.

A matched column joining any row in R to a row outside R would give a directed arc leaving R: take its incidence in the row inside, and the complement of the other incidence outside. This contradicts forward closure. Therefore the rows of R form a union of unsigned row components, including every row in the unsigned component of any U row. Conversely every vertex reached from U lies in a row connected to a U row by forgetting signs along the directed path. Moreover any effective edge maps to an unsigned walk; since U is connected in the effective graph, all U rows lie in a single unsigned row component. So R is exactly both literals of every row of that component, and its exterior rows are exactly U. This proves the lemma.

In particular, if the unsigned component contains an exterior row, both copies of each internal row in it are reachable from exterior sources. Complement-reversal also supplies a path from each such literal to an exterior sink, so every arc in the component occurs on an exterior-to-exterior directed walk (not necessarily a simple path). Internal-only components are not covered by this statement. No assertion that mere unsigned connectivity implies metric feasibility is made.

## 3. Geometric consequence and an explicit forbidden closed set

In a hypothetical actual dissection, the analytic Connected theorem gives a simple direction-group path from T to S. Its intermediate vertices are internal run groups (if any), each a single row. Thus there exists an unsigned row path from some T row to some S row. The preceding lemma implies their unsigned component has a connected effective exterior graph containing both types. In a connected graph with both types there is at least one edge across the types. Therefore

    some T positive exterior literal reaches some S negative exterior literal.

This is stronger than just saying the collapsed direction-group graph is connected. In particular it addresses possible wrong-sign transitions at internal runs: those transitions may block a particular unsigned path, but with strict positive metric cannot block every effective T-to-S path.

A direct cut witness if this effective connection is absent can be constructed without first forming the effective components. Let R=Reach(all three T positive literals), including the sources. By hypothesis no S negative literal is in R, and no S positive literal is reachable (all exterior positives have indegree zero). Let m be the number of T negative literals in R. Then

    d(R)=(3-m)B.

If m<3, R is a forbidden closed set with positive demand. If m=3, it has zero demand. If any arc enters R, this is the forbidden strict zero-demand cut. Otherwise R is closed in both directions; the complement-path argument of §2 shows it is a union of full rows, and there is no column connecting one of those rows to any outside row. This contradicts the unsigned T-to-S path forced by the actual geometric Connected theorem. Hence for every candidate with the geometric connectivity property but no effective T-to-S path, this specific R is a positive-demand or strict zero-demand cut.

This proof uses no enumeration of covers, pairings or candidate dual vectors. It directly connects actual corner capacities and normal crossings (the reason the unsigned path must exist) to an explicit cut in the signed metric graph. The companion Hall theorem also forces some effective T-to-T reachable pair since 3B>4, and the existence of an odd-T nonbipartite effective component. These necessary properties coexist; they do not alone force a SAME-side reversed pair (Half) or a SAME-exterior-group forward pair (Anchor).

## 4. Internal runs and limit of the new reduction

Connected also implies every internal run row has an unsigned path to an exterior row: start at its group and follow a shortest path to either exterior group, whose intermediate groups are individual runs. Under positive metric the component reduction of §2 therefore applies to every internal row. This excludes completely isolated zero-demand row components in actual diagrams, even ones for which the homogeneous signed length system might by itself admit positive cyclic flows.

The original strict Hall criterion still contains more information than unsigned connectivity and this component lemma: it checks actual demands and every noncyclic arc. Nothing here proves that all residual non-Half or non-Anchor pairings violate Hall. In particular no inference from an abstract metric-feasible graph to realization by three Jordan pieces is valid. The new work removes Connected from the geometric event enumeration and gives explicit Hall obstructions for absent effective mixing; completing the general Half/Anchor or alternative field exclusion remains open in this audit.
