# Follow-up 04: finite synchronization of all straight passes and a refined mixed-area equation

2026-12-05 JST. Parent audit c99ed49e6bdfe2548f3c838388e5d906d18278c0.
Compression pin 7c6333b9a859903d23d6d8aa7310a9a4ff391139.
This part uses R4 finite residual saturation through the previously proved full Connected theorem and the actual R5 corner diagram. It does not use the finite model generator, the computational Half/Anchor/Connected claim, or any enumeration of covers and pairings. The companion exterior holonomy/surface and finite-rotation divisibility theorems do not require this part.

## 1. All pass-point chains are finite

Use the point-state system of FOLLOWUP-03-STRAIGHT-RETURN.md: Ω is the finite disjoint union of open selected carrier occurrences in the two placements, E the exterior states, B the through-carrier states at genuine passes, |B|=f<=2. C is a free isometric involution of Ω. I is the ordinary shared-point involution on Ω minus (E union B). The point graph has degree one at E and B and degree two elsewhere. It is not claimed finite as a graph of points. The exterior first-return theorem proves that only c<=f singular exterior starts occur (those whose finite path ends at B), c≡f mod2, and all other exterior points have finite regular return itineraries; each original exterior leaf has a finite partition into return intervals with exactly these extra cut points.

Here we show that each point path starting from B ends finitely at either E or a DIFFERENT member of B. If f=0 this is vacuous. If f=1, parity gives c=1; the unique B connects to E. If f=2,c=2 both B connect to E, by injectivity of singular paths. If f=2,c=0, either a finite B-to-B path joins the two, or both have infinite paths. We must rule out the latter.

Suppose both B paths are infinite and c=0. Consider the finite selected WHOLE-carrier C/I graph used in FOLLOWUP-02. A leaf is an original exterior leaf or an unmatched internal run carrier. Full Connected (proved analytically there without finite enumeration) forces some whole-carrier path from an exterior leaf to a run leaf: a path in the collapsed direction-group graph from the exterior set to a run starts with such an edge. Let R be its terminal unmatched internal carrier. Every preceding C and whole-overlap link transports the full open carrier. No whole internal matched carrier can have a genuine pass in its interior in that placement, since at such a pass its opposing owners stop there.

If R contains a B point in its open interior, backtrack that point through the preceding whole-carrier itinerary to the starting exterior leaf. Every interior I switch is ordinary. This is a finite B-to-E path, contradiction.

Otherwise R has no pass in its interior. As an unmatched run carrier it has at least one endpoint p that is a pass in the interior of the opposing through carrier: absent interior passes, its other owner is constant on the open segment, and if both endpoints were simultaneous stops the overlap would be whole. The overlap on R's open interval is with the longer opposing carrier, and p is a member of B on that opposing carrier.

Since c=0, the starting exterior leaf is ONE whole nonsingular first-return interval with a finite regular itinerary. Follow the limit of that itinerary as the starting point approaches the endpoint corresponding to p in R. Up to arrival at R this uses the whole-carrier path. The next I branch sends the limit to the B point of the opposing through carrier (although I is not defined at that endpoint of its branch). From that B point take C, then continue following the same finite limit itinerary as long as its states are ordinary interior. A point strictly in an open carrier remains in an open carrier under C; regular I also sends interior to interior and has a neighborhood branch. Thus the continuation either hits B or reaches the final exterior state in finitely many steps. This is a finite path starting at B. It cannot return to the very same B by a nonbacktracking path (B has degree one). Again contradiction.

We have ruled out both B paths infinite. All B point chains are finite, as asserted. This step uses the previously proved full Connected for the original whole-carrier graph; the exterior-only return theorem alone does not assert finite B chains disconnected from E.

## 2. Synchronized straight refinement without a run metric subsystem

Cut the selected carriers at every state on these finitely many finite B-to-E or B-to-B point chains, including their endpoints. The chains are disjoint as point-graph components; there are at most f such chains. At ordinary shared internal cut points both owner occurrences are included, at a pass the through owner is cut and the two short owners already end there, and at E the new exterior point is one of the c singular exterior starts. This is a finite set, with no uniform bound claimed on the number of internal steps or cuts.

The cut set is preserved by C and by I wherever defined: it is exactly a union of entire finite point chains. Consequently every refined selected subsegment has a whole congruent copy, and every internal refined selected subsegment has a whole opposite shared twin. To check the latter, its open interior contains no pass, hence its local shared partner is constant; a partner's endpoint or subdivision cut cannot lie strictly inside the first subsegment except at a genuine pass (now cut) or an ordinary I-paired cut (propagated), both impossible. Endpoint extension is excluded by the same argument with owners interchanged. Thus the refined selected occurrence graph has only exterior leaves, with all internal overlap links whole. Its exterior pairing is exactly the earlier point first-return pairing: on each refined exterior interval the whole-carrier path transports all its regular points, and the point return is unique. There are no further exterior cuts beyond the same c.

The metric subsystem for exterior transport now consists of just the seven exterior side equations and a positive length variable for each actual matched interval pair. There are no unmatched internal run rows. This is a geometric construction of a finite synchronized subdivision of the SELECTED straight skeleton, not a claim that arbitrary Jordan residual arcs have been polygonalized.

For the full retained diagram use the existing R4 finite residual theorem and R5 whole-matched W arcs. The new cuts occur only in the interiors of selected carriers; W arcs remain unchanged. Split each selected occurrence accordingly in the finite intrinsic cycle. All refined retained arcs have whole congruence links and whole shared twin links except exterior leaves. No new partial overlaps remain. All true sites are retained, including the formerly omitted through-owner occurrence of angle π at a pass. Every new ordinary cut site has two angle-π occurrences; every new exterior cut site has one angle-π occurrence. At any pre-existing ordinary site the previously retained angles remain unchanged. This gives an actual finite corner graph D' with all first-exit angles (a new flat straight occurrence is exactly π).

## 3. How the angle graph changes, and endpoint capacity

Let D be the R5 actual corner graph before this refinement. Each finite B-to-E or B-to-B point chain adds a path of flat congruence edges: its internal physical sites are ordinary two-owner cuts with degree two, and each B endpoint attaches at the existing degree-two pass vertex, increasing its degree to three. An E endpoint is a new exterior flat degree-one vertex. Distinct chains cannot intersect at an ordinary cut site, since I joins both owner states there and hence puts them in the same point component; the B sites are unique through states. Thus D' is obtained by adding these paths, not by arbitrarily reassigning corner components.

All new edges have shifted angle weight θ-π=0. The old pass site charge is unchanged: its formerly omitted π occurrence is now included, increasing retained degree by one and decreasing omitted-pass count by one. New ordinary or exterior flat sites have charge zero. The exact R5 charge balance in each D' component remains valid. Every refined exterior interval pair's corresponding endpoint flags follow actual C/I slot paths staying in one D' component, even when the original whole-carrier paths were stopped by a run leaf. No endpoint equivalence is manufactured by mere numeric coordinate equality.

Write q_X,b_X,j_X,d_X as in the earlier reports (interior triples, total exterior ports, distinct exterior junctions, double ports). Then after all passes are retained, the total degree-three count in D' is

    d3=q_T+q_S+d_T+d_S
       =(4-j_T)+(4-j_S)<=3.

All other sites are degree 1 or 2. Degree-one sites are the three T tips, the unsplit S tips, and the c new exterior cuts. Split S tips have their actual retained degree, not degree one. For every component H with l_H degree-one sites and cycle rank beta_H,

    l_H=2-2 beta_H+d3_H.

By charge modulo 6 all three T tips lie in one component Y (a component containing m_T T tips and n_S S tips has 2m_T-3n_S=0 mod6). Let u be the number of unsplit S tips in Y, and c_Y the number of added exterior cuts in Y. Then

    u+c_Y+2 beta_Y=d3_Y-1<=2.                  (CAP)

This is an actual geometric capacity bound on the NEW refined exterior endpoint classes: every class is contained in a D' component; in particular a class containing a T tip cannot contain more than two unsplit S tips plus added flat cuts, and if Y has a cycle it contains neither. This corrects the possible loss of angle/end-contact information when the run variables are eliminated merely through signed Hall reachability or a bare exterior length pairing. The same leaf/rank identity holds for classes in every other component.

One may also use the exact ribbon-neighborhood interpretation of the old trace bound in this fully whole-matched D'. At each actual physical site thicken it to a disk, placing the incident corner edges in their actual local link order (cyclic interior order, or exterior chain completed by the exterior gap). Attach a band for each congruent corner edge, its two sides following the two actual incident flags under congruence. At a physical site the shared flag links correspond to adjacent sectors, and the two fixed exterior flags join along the exterior gap. Thus every boundary circuit of this regular neighborhood is either a closed slot orbit or one refined exterior endpoint class. This is a surface thickening of a multigraph with an explicitly given rotation/twist system, not a claim that D' embeds in either original polygon. If H is connected, let c_H count exterior endpoint classes in it and z_H the number of boundary circuits not meeting exterior flags (closed slot orbits, counted as unoriented circuits). Let e_H be the Euler genus of its thickening. Its Euler characteristic is 1-beta_H. Therefore

    beta_H+1 = c_H+z_H+e_H.

In particular the old trace bound is recovered, with the precise costs of closed slot circuits and nonplanar thickening included. The two fixed flags at every exterior site are crucial for the equality c_H equals its number of exterior boundary circuits. No such equality is assumed for the old unmatched run diagram with four or more fixed flags at a site.

These new constraints, together with FOLLOWUP-04-ENDPOINT-SURFACE.md's global bounded-genus inequality and affine holonomy, give an exterior-only length system with a smaller geometric endpoint contract. The full corner graph is still used here to supply CAP and the local rank identities; we have not proved that all remaining refined exterior pairings are impossible.

## 4. Mixed-area identity with the genuine-pass correction removed

Return to the remaining mixed finite-rotation family of FOLLOWUP-03-SPLIT-FIELD.md, with notation a,h,E0,K0=E0∩R,L0=K0(a), mu' = tau(mu), tau the quadratic automorphism a->-a, and a complex unit c0 satisfying c0²=mu/mu'. As proved there, both real and imaginary parts of c0 are nonzero. Use the aligned exteriors (all their unit directions in E0) and any L0-linear P_R:R->L0 fixing 1. Let P be coordinatewise complex projection, X(p)=P(p), Y(p)=c0 tau(P(p)).

The mixed endpoint determinant

    M(p,q)=det(X(p),Y(q))+det(Y(p),X(q))

has an invariant full owner-cycle sum across each actual piece congruence, because both embeddings intertwine the original linear part and their translation terms telescope. The determinant sign cancels the positive traversal reversal for reflections. This was proved in FOLLOWUP-03-SPLIT-FIELD.md §3.

Use the newly refined full retained diagram. EVERY shared raw atom is now a whole twin, and EVERY refined atom is transported whole by congruence. Thus the mixed determinant summed on refined owner cycles cancels directly to the sum on the refined exterior intervals in each placement. In particular there is no need to merge raw subdivisions into old maximal carriers and there is NO genuine-pass subdivision defect. Curved W arcs are used only by their actual endpoints and whole matching, as in R5.

For each full exterior side, list the lengths of its refined intervals in positive traversal order. If their projected values are x_i=P_R(l_i), y_i=tau(x_i), the exact subdivision defect over that side is

    Im(c0) sum_(i<j)(x_i y_j-y_i x_j).

This is the previous alternating bilinear expansion, with exterior directions u in E0 and tau(u)=u. Let E_X^ref denote the sum of these wedges (without Im(c0)) over the refined sides of X. The full exterior mixed sums for T,S are respectively 4h Re(c0) and -4h Re(c0), as before, since their edge differences under X,Y have opposite a conjugation signs only for S. The invariant owner-cycle sums now give the simpler necessary identity

    8h Re(c0)/Im(c0) = E_S^ref-E_T^ref.         (MA-ref)

This holds for EVERY allowed P_R. It depends exclusively on the ordered EXTERIOR return-interval lengths, with no run lengths, no unknown internal subdivision defects, no Half or Anchor assumption. Its derivation uses finite synchronization and the already supplied finite residual diagram. It is not claimed as a residual-free identity for arbitrary curved boundaries without that diagram.

### Integer skew form and its consequences

Index the m actual exterior interval pairs. Both intervals in a pair have one common actual length l_j>0. Write l=(l_j). The seven row equations are A l=(2,2,2,a,a,a,a), with A integer nonnegative (each column has total 2, including a doubled same-side incidence). With x_j=P_R(l_j), y_j=tau(x_j), the right side of (MA-ref) is x^T B y for an integer skew-symmetric matrix B obtained by summing over full sides: for each ordered pair of positions i<j along that side, contribute +1 to B_(pair(i),pair(j)) and -1 to the reverse entry for S, with opposite signs for T. If the same pair appears twice, its wedge contribution is zero. The order is the actual positive boundary order of each polygon. No enumeration of possible B matrices is needed to state this identity for the actual pairing.

Write x=u+a v with u,v in K0^m, so tau(x)=u-a v. Then

    A u=(2,2,2,0,0,0,0),
    A v=(0,0,0,1,1,1,1),
    x^T B tau(x)=-2a u^T B v.

Let mu=U+a V, U,V in E0, V nonzero. By the unit relation for c0,

    Re(c0)/Im(c0)=i(c0²+1)/(c0²-1)
                =i(mu+mu')/(mu-mu')=i U/(a V).

Combining with MA-ref yields

    i U/V = -(1/4) u^T B v.                    (Q-ref)

This is a concrete exterior arithmetic constraint on the reversing multiplier, for every L0-linear projection fixing 1. The right side is necessarily real in K0, as also follows from the norm of mu. No positivity of u,v or their conjugates is assumed.

For use in further work, the free length variables can be tested by ordinary linear algebra. Choose a basis 1,t_1,...,t_k over L0 of the finite span of 1 and all exterior l_j. Expand l=L^(0)+sum L^(alpha) t_alpha with coefficient vectors in L0^m. Each L^(alpha), alpha>=1, lies in ker A. Any assignment P_R(t_alpha)=z_alpha in L0 extends to an admissible P_R, so the quadratic expression x^T B tau(x), x=L^(0)+sum z_alpha L^(alpha), is CONSTANT as z_alpha vary independently in L0. In particular the associated bilinear/quadratic coefficients must vanish (substitute z_alpha=r_alpha+a s_alpha with independent r_alpha,s_alpha in K0 and compare polynomial coefficients over an infinite field). This gives a test of actual linear dependencies of exterior lengths, rather than assuming all conjugated lengths are positive or all unknowns can be independently specialized. If the actual basis coefficients happen to be rational over Q(a), (Q-ref) also forces iU/V rational by setting every free projection to zero. No such rational-coefficient property is claimed for all actual diagrams.

The algebraic parameter n must additionally be a multiple of 12 by FOLLOWUP-04-FINITE-ROTATION.md. For those remaining n, no general contradiction from Q-ref, the rank/holonomy/surface constraints, or the exterior metric has yet been obtained.

## 5. Status

We have replaced all unmatched internal run variables by finite synchronized subdivision, and retained the actual refined endpoint incidences and first-exit angles. The finite original corner graph is still used to prove full Connected and the mixed determinant balance. No new global enumeration was performed, no proof of the full theorem is claimed, and no Lean implementation, kernel checking or literature-priority investigation was carried out in this continuation.
