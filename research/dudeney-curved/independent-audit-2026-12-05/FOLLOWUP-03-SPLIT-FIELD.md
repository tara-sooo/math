# Follow-up 03: split-direction endpoint invariant and a quadratic-extension mixed-area identity

2026-12-05 JST. Parent 29db4059af25021d5a860650fcd597f7c36f0696.
The first theorem below uses the actual finite selected straight skeleton and the residual-free alignment of FOLLOWUP-03-STRAIGHT-RETURN.md, not the full corner diagram. The last identity uses R4/R5's finite residual/actual chord diagram, but no finite model or pairing enumeration. All original Jordan/reflection hypotheses are retained.

## 1. Setup

Normalize T to side 2, S to side a=3^(1/4), h=a²=√3. Gauge by a majority-sign original piece motion in the mixed-sign case. Suppose the relative preserving generator has nontrivial finite rotation multiplier lambda of order n. Center it by translating the common coordinate origin to its actual fixed point, writing

    r(z)=lambda z,      s(z)=mu conjugate(z)+b,      |mu|=1.

The reversing generator may be a reflection or glide. The T horizontal direction is unchanged by centering. Apply the relative word alignment of FOLLOWUP-03-STRAIGHT-RETURN.md §7 to the target only (all its actual motions remain in the same G=<r,s>). Both target exterior unit directions now are rational multiples of π/6 in the T frame, with a shared positive-length interval.

Put E0=Q(zeta_lcm(n,12)), a finite cyclotomic field containing i,h,lambda and all the exterior unit directions; K0=E0∩R, its real subfield. It contains h but not a, and neither does E0: if a∈E0 it would be in K0, contradicting total reality. If mu∈E0 then all relative linear entries are in K0 and the preceding fourth-root field theorem already excludes this case. In this file concentrate on the remaining mu∉E0 case. A reflection maps E0 unit directions to a disjoint class mu E0, while all preserving linear elements are powers of lambda.

Set d=mu conjugate(b) and W=span_E0{b,d}. All translations of all affine words in G lie in W: lambda W=W, the antilinear map z↦mu conjugate(z) interchanges b,d and conjugates their E0 coefficients, and the generator translations lie in W. This uses only the two-generator affine form, no restriction on the Z-rank or closure of translations.

## 2. A new signed endpoint invariant using separate direction classes

Let P:C→E0 be ANY E0-linear map annihilating W. Such maps need not be continuous; they are used only on finitely many actual straight endpoint evaluations. Define D0 to be the set of unit complex numbers in E0, D1=mu D0. These sets are invariant under sign change, disjoint because mu∉E0, preserved by the orientation-preserving linear subgroup, and interchanged by every reversing linear element.

For p on an unoriented line L with unit direction u∈D0 define

    F_0(p,L)=Im(P(p)^2/u²).

Changing u to -u does not change F_0. Under any preserving g, its multiplier is lambda^k∈E0, its translation is in W, so P(gp)=lambda^k P(p), and F_0(gp,gL)=F_0(p,L). Extend to an evaluation F on all flags by:
- on D0 use F_0;
- on D1 use F(p,L)=-F_0(s^{-1}p,s^{-1}L);
- on directions outside D0 union D1 use zero.

This is well-defined, since s^{-1} takes D1 to D0. On D1, invariance under a preserving g follows by s^{-1}gs∈G^+ and the preceding F_0 invariance. A reversing g exchanges D0,D1; s^{-1}g or gs is preserving, so F(gp,gL)=-F(p,L). Other directions remain outside the two-class union under G. Thus F is det-equivariant on every flag.

For a straight directed interval p→q on L, J=F(q,L)-F(p,L) is antisymmetric, additive on subdivisions, and det-equivariant. It obeys the actual selected-skeleton cancellation principle of FOLLOWUP-2026-12-05-GROUP.md §1.2. No vanishing of the arbitrary-Jordan curved boundary or rectification is assumed; only the selected straight overlap atoms are summed.

On the exteriors all directions are D0. The regular-polygon endpoint calculation in the previous GROUP.md §3 gives the complex sums before taking imaginary parts:

    sum_T (P(q)²-P(p)²)/u² = -4i h P(1)²,
    sum_S (P(q)²-P(p)²)/u² = -4i P(a)².

For clarity, each polygon side with directed vector v r_j (r_j the nth roots of unity for that polygon) has midpoint center minus i k_n v r_j, k_n=1/(2 tan(π/n)). The midpoint difference-of-squares formula yields 2P(v)P(center)/(u_0² r_j)-2i k_n P(v)²/u_0²; the first terms sum to zero. For T v=2,u_0=1,k_3=1/(2h); for S v=a u_0 with u_0∈E0,k_4=1/2. This gives the displayed sums, independent of the locations of the two centers.

Equality of the signed real J sums gives Re(P(a)²)=h Re(P(1)²). The same identity holds for the admissible map (1+i)P, whose square factor is 2i. Hence the imaginary parts also agree, and

    P(a)²=h P(1)²   for EVERY E0-linear P annihilating W.

If P(1)≠0 then P(a)/P(1) is a square root of h in E0, impossible. Therefore P(1)=P(a)=0 for all these maps. Linear functionals on C/W separate nonzero vectors (basis extension). It follows that 1,a∈W. They are E0-independent, while W has dimension <=2. We have proved the exact necessary condition

    W=E0+E0 a=E0(a),     dim_E0 W=2.                          (W)

In particular b,d are independent over E0 and lie in this quadratic field. Since W is conjugation-stable and b≠0, mu=d/conjugate(b)∈E0(a). The relative real linear field K is contained in K0(a), and K0 K=K0(a) (mu is not in E0, or use the previous necessary a∈K). This is stronger than the previous general even-extension-degree condition: in this finite-rotation mixed family the extension after adjoining the rational rotation field is exactly quadratic.

The projection uses a field E0 which deliberately does NOT contain the reversing multiplier. Its lack of commutation with the reflection is repaired by the separate direction-class definition of F, not by incorrectly assuming P commutes with all of G.

### 2.1 Genuine reflections/glides and the translation rank

For every integer k, the reversing relative word r^k s has translation lambda^k b and multiplier lambda^k mu. Its square is the translation by lambda^k b+d. If this word were a true reflection, that vector would vanish, contradicting E0-independence of b,d. Therefore every r^k s is a genuine glide reflection. In particular the original relative reversing generator s cannot be a true reflection, even when its full coefficient field already contains a. This does not assert that G contains no reversing involutions among longer words.

For a true reversing generator s with mu∉E0, the exclusion above is residual-free. If mu∈E0 the old fourth-root field theorem excludes it using the finite residual theorem. Thus the whole finite-rotation/true-relative-reflection regime is excluded by the combined results.

Let F=Q(lambda), with phi(n)=[F:Q]. Every group translation lies in F b+F d by the same composition argument, so its rational span has dimension at most 2phi(n). The translations s² and s r s^{-1} r have vectors b+d and (1-lambda^{-1})b, respectively (the latter conjugates the center of r to b and inverts its rotation). Conjugating them by powers of r supplies their lambda^k multiples. Since 1-lambda^{-1}≠0, the Q-span contains F(b+d) and F b, hence F b+F d. Independence over E0 implies independence over F. The translation subgroup thus has EXACT rational rank 2phi(n). By FOLLOWUP-03-AFFINE-AND-DISCRETE.md, n is even >=4 in this remaining regime, and the translation subgroup is dense in the actual plane. The case n=2 is discrete and excluded; n odd or n=1 is excluded by the prior direction/field condition.

In particular the residual mixed finite-rotation family now consists of algebraic affine generators in the centered quadratic extension E0(a), a genuine glide s with b and mu conjugate(b) independent, and dense translations. This is still a nonempty abstract parameter regime: e.g. choose n=4, b=1, mu=(1+i a)/(1-i a). Then mu∉E0 for E0=Q(zeta_12), b and mu are independent over E0, and their E0-span is E0(a). This example only exhibits the algebraic restrictions, not a dissection or the additional exact geometric identities below.

## 3. A mixed-area identity using the real quadratic conjugation

This section targets exactly the remaining finite-rotation mixed field. It uses R4's finite-residual theorem and R5's actual retained-arc and raw shared-atom determinant mechanism, plus the analytically proved full Connected theorem from FOLLOWUP-02. No Half, Anchor, cover enumeration or metric computation is used.

Let L0=K0(a)⊂R. Let tau be the nontrivial automorphism of E0(a)/E0 sending a→-a, commuting with ordinary complex conjugation (it fixes E0 and sends the real a to a real value). It restricts to a real embedding of L0. Put mu'=tau(mu); since mu conjugate(mu)=1, mu' is unit. Choose a unit complex c with c²=mu/mu'. Then c mu'=mu conjugate(c). Both Re(c) and Im(c) are nonzero:
- Im(c)=0 would give c²=1, mu'=mu, hence mu∈E0.
- Re(c)=0 would give c²=-1, mu'=-mu, so mu=a w for w∈E0. Its norm equation gives w conjugate(w)=1/h. An automorphism of the cyclotomic E0 sending h to -h commutes with complex conjugation, and would make a squared complex modulus negative. Impossible.

Choose ANY L0-linear projection P_R:R→L0 fixing 1, and let P be its coordinatewise complex extension. For each actual point p define X(p)=P(p), Y(p)=c tau(P(p)). These are additive and need not be continuous. For every relative affine motion g with linear part A,
    
    X(gp)=A X(p)+X(t_g),     Y(gp)=A Y(p)+Y(t_g).

Indeed A is either multiplication by lambda^k or lambda^k mu conjugation. Its coefficients are in L0, and for the latter the equality c tau(lambda^k mu)=lambda^k mu conjugate(c) gives the second intertwining identity. Thus both embeddings transform by the SAME original orthogonal matrix, with possibly different translations.

For any ordered endpoints define the alternating bilinear (over the underlying additive maps) mixed determinant

    M(p,q)=det(X(p),Y(q))+det(Y(p),X(q)).

For a complete finite directed owner boundary cycle, its M-sum is invariant under every actual congruence with positive traversal correction. Indeed the translation terms telescope separately in X,Y, and det(A) is canceled by reversal of positive traversal under reflection. This also holds for curved retained arcs when M uses their actual endpoints only.

### 3.1 Exact defect on a subdivided straight interval

Suppose a directed actual straight interval is subdivided consecutively with positive lengths l_1,...,l_m in unit direction u. Additivity of X,Y and alternation of M give

    sum M(p_(j-1),p_j) - M(p_0,p_m)
       = sum_(i<j) M(l_i u,l_j u)
       = det(u,c tau(u)) sum_(i<j) (x_i y_j - y_i x_j),

where x_i=P_R(l_i), y_i=tau(x_i), when u∈E0(a) (as for the directions used below). The first identity follows by expanding about p_0, and the second by X(l_i u)=x_i u, Y(l_i u)=y_i c tau(u). This is an actual algebraic subdivision defect, not an assumption that the two projected point sets trace a common plane line.

All exterior directions are D0. All genuine pass directions lie in D0 union D1 by the earlier full Connected theorem: propagation from the T unit side directions along actual leaf transport uses H and the fixed regular-polygon rational rotations and sign on a run. Thus det(u,c tau(u)) is Im(c) on D0 and -Im(c) on D1 (for u=mu v, v∈D0, c tau(u)=mu conjugate(c)v). Define

    W(parent)=epsilon(u) sum_(i<j) (x_i y_j-y_i x_j),
    epsilon=+1 on D0, -1 on D1.

The subdivision defect is exactly Im(c) W(parent). Reversing the order of the parent intervals reverses W, as required. No defect is assigned to an uncut curved retained arc.

### 3.2 Exterior/owner balance and the new necessary equation

For each placement let E_X be the sum of W(parent) over full exterior sides, subdivided at actual exterior junctions. Let Q_X be the sum of W(parent) over all selected OWNER carriers subdivided at genuine passes (ordered in actual positive owner traversal). This latter sum is over passing owners/carriers, not over geometric run banks indiscriminately. A two-pass parent uses the full ordered pair sum above.

Use the actual raw shared atoms of R5 §5: on each placement opposite raw endpoint orders cancel, even for actual nonlinear W arcs. Regroup by retained parents; only genuine passes produce a subdivision defect. Regroup exterior raw atoms by full exterior sides; they produce the exterior defects. Hence

    retained owner M sum = full exterior M sum + Im(c)(E_X-Q_X).

The retained owner M sums are equal across placements by the congruence-cycle argument. For T, its projected edge differences under X equal the original ones and under Y equal c times them, so the full exterior sum is 2 Re(c) times its ordinary double area 2h, i.e. 4h Re(c). Translation of either embedding cancels. For S, X has the original edge differences a u, Y has -c times them because tau(a)=-a and tau(u)=u for exterior directions. Its full sum is -4h Re(c). We used the elementary identity det(x,c y)+det(c x,y)=2 Re(c) det(x,y) for multiplication by a unit c; the sine terms cancel.

Subtract the equal retained sums to obtain the new necessary identity, for EVERY L0-linear P_R fixing 1:

    8h Re(c)/Im(c) = E_S - E_T + Q_T - Q_S.                    (MA)

In particular the right side is nonzero. It depends on actual ordered sublengths (including their quadratic conjugates) and the two direction classes of genuine passes, not just membership a∈K. With f=0 it consists only of the exterior subdivision sums. If every subdivided parent has projected sublengths whose conjugates are a common scalar multiple of themselves, all its wedges vanish; if that holds for every parent for some allowed projection, (MA) is a contradiction. No such property is asserted for every remaining geometric realization.

The equation is a genuine new constraint but not yet a contradiction for the full remaining family. A complex embedding is not an isometry of the actual real geometry, and positivity/containment cannot be applied to the conjugated lengths without further argument. In particular tau need not preserve the sign or magnitude of an arbitrary positive element of L0. A mixed determinant with no subdivision correction would be invalid: the two embeddings of a straight carrier need not form a collinear combined lift. Formula (MA) records the exact correction instead of assuming it vanishes. The defect method may provide a route combining the small genuine-pass/exterior-junction budgets, metric equality and actual angle constraints.

## 4. Remaining regimes and scope

The full theorem is still not proved anew. In uniform signs and mixed infinite-order rotation, the earlier algebraic multiplier/fourth-root restrictions and the new dense-translation and actual supporting-line/interval constraints apply; no general elimination of their remaining algebraic parameters is obtained. In finite-rotation mixed signs the quadratic-extension glide family satisfying (W) and (MA) remains to be excluded. The conditional Half/Anchor interval results do not force both original events for every actual diagram. The new straight-return method removes internal run metric variables for exterior transfer, but a new proof connecting all refined endpoints to sufficient geometric charge/angle constraints is still required to replace the entire finite combinatorial claim.

No new finite checker replay, Lean compilation, formal kernel result, or literature-priority investigation was performed in this continuation.
