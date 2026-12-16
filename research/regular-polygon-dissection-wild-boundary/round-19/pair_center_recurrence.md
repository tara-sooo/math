# Pair-center recurrence forces a straight triple interval on long whole words

**Classical results; no angular-rank or area premise.** A nonrepeating actual whole-carrier tail of length \(L>0\) forces one full closed triple set to contain a straight interval of length at least \(L/2\). More generally a nonrepeating actual word which transports a common two-sided segment of margin \(\delta>0\) through its successive pair contacts must recurrently approach a compact pair-collision locus. At every point of that locus, the full triple set contains a straight arm of length \(\delta\). Thus when the full triple sets contain no straight intervals, a finite mismatch capacity, or the weaker logarithmic **endpoint-margin** capacity below, implies exact D3 affine balance. This concerns full closed contacts and works even for good-owner leakage and positive-area full triple sets.

## 1. Pair-center collision

In placement \(P\) put
\[
 M_{P,ij}^{\delta}=
 \{p:\ \exists\,v,\ |v|=1,\ [p-\delta v,p+\delta v]\subset F_{P,i}\cap F_{P,j}\},
 \qquad
 C_P^\delta=\bigcup_{\{i,j\}\ne\{k,l\}}
    (M_{P,ij}^{\delta}\cap M_{P,kl}^{\delta}).
\]
These are compact by compactness of the hosts and the direction circle and by closed inclusion. If \(p\in C_P^\delta\), two distinct pair contacts have through-segments centered at \(p\). The [slit-cross lemma](triple_through_arm_area.md) forces a full triple segment: in the collinear case the whole central length \(2\delta\) is triple; otherwise some entire arm of length \(\delta\) is triple, since four alternating pair-arm contacts outside the full triple set would give a forbidden crosscut in the slit disk. Endpoints can be included by closedness. In particular when full triple contact contains no such straight interval, the pair-center sets are disjoint. One can restrict the direction variable to any compact set of directions containing the word's directions, in which case the forced straight arm belongs to that same direction set.

For every \(\epsilon>0\), the pieces
\[
        M_{P,ij}^{\delta}\setminus N_\epsilon(C_P^\delta)
\]
are mutually disjoint compact sets and hence positively separated within their finite family. Membership in the safe pair is therefore uniformly determined for sufficiently close centers of safe words, even at points where a third closed owner meets without a through-segment.

## 2. Every actual nonrepeating whole word approaches the collision locus

An actual whole segment word means a nonbacktracking alternating word in the actual \(f_i\) and \(f_i^{-1}\), with the same segment rigidly transported at each step and lying in both entered and exited frontiers at every internal state. Use a closed symmetric subsegment of margin \(\delta\), and track its center. “Nonrepeating” refers to actual affine maps with placement tags, not just to formal words. The usual D3 whole-carrier escaping tail has this property with \(\delta=L/2\) at its midpoint. At any fixed interior parameter of that carrier, use the smaller symmetric subsegment about that parameter instead.

First a complete forward whole word with nonrepeating tagged frames cannot have all its internal centers in the safe sets for one \(\epsilon>0\). Specify the entering label and the placement. Two sufficiently close safe centers with the same entering label and placement have the same realized pair, by the uniform separation above. Their exited labels are therefore the same, and their next centers are obtained by the same actual isometry. Along safe forward words this inductively preserves the distance and the entire future label itinerary. Compactness gives finitely many such symbolic futures: choose a small mesh in the bounded host and one mode of entering label and placement, so all surviving starts in that mesh cell have the same future. The future along one whole word must therefore be eventually periodic, including its placement tag.

Let \(H\) be the actual isometry of a symbolic period after the transient. Its forward iterates keep the entire transported subsegment in one closed carrying frontier. A nonzero translation or glide reflection is unbounded. A finite-order \(H\) repeats an actual tagged frame. An infinite-order rotation would plant a complete circle in that frontier by iterating any point of the nondegenerate segment other than its center, even if the tracked midpoint itself is that center. The two-domain frontier cannot contain a complete circle along with a straight segment: connected interior and exterior then make the core exactly the corresponding closed disk. These possibilities exhaust plane isometries, proving the assertion.

In fact a nonrepeating whole word has **bounded gaps** of visits to \(N_\epsilon(C_S^\delta\sqcup C_T^\delta)\), for every fixed \(\epsilon>0\). Otherwise choose arbitrarily long safe blocks. Pass to a subsequence with convergent beginning centers and unoriented segment directions, constant entering tag, and constant finite initial subwords by diagonal extraction. Each fixed finite initial word remains admissible on the limit segment by closedness of the frontiers, and all its centers remain safe. No two of its prefix affine maps with the same placement tag can coincide, as the same finite subword occurred in an original nonrepeating block. This gives a complete safe nonrepeating forward word, contradicted above. In particular such a tail is impossible when the collision sets are empty. Applying the argument at the midpoint and margin \(L/2\) proves the quantitative straight full triple interval assertion.

## 3. Endpoint-margin capacity for arbitrary D3 rays

Work in any actual oriented affine-line orbit and its tagged line/arclength stationary germ law. Use the [countable slit-trace exceptions](../round-17/rank_two_carrier_capacity.md), §1: almost every seed develops through-carriers at every chosen edge along the ray, regardless of the sizes of the full triple sets. The reason is that on each whole straight carrier each closed owner has finite trace, so it has a through-carrier at every contact except at finitely many trace endpoints. There are only countably many carriers and actual words. No arclength or area bound on the entire frontiers is needed.

For a through-carrier \(J_i\) at a line point \(x\), let \(m_i(x)>0\) be its distance to the nearer endpoint. Take
\[
 \Psi_{P,\ell}(x)=\min\!\left(1,\ \max_{i,j}
                              |\log(m_i(x)/m_j(x))|\right),
\]
setting it zero when fewer than two through-carriers are present. This is measurable from the countable family of overlapping carrier intervals. Actual label transports preserve this symmetric margin for that label; changes occur only at tag switches. If
\[
        \sum_{P,\ell\in\mathcal O}\int_\ell
                       \Psi_{P,\ell}(x)\,d\mathcal H^1(x)<\infty ,
\]
the disjoint measure-preserving D3 escaping layers make the sum of the weights along almost every escaping path finite. There are then only finitely many actual log-margin jumps of magnitude \(\ge1\), and the smaller jumps have summable absolute magnitude. The successive margins thus have a positive lower bound along a tail. Choose a smaller fixed \(\delta>0\); at every later switch the symmetric length-\(2\delta\) interval about the current point belongs to both full carriers and is transported exactly by the chosen actual rigid motion. This gives the common whole segment word of §2 even if the **full** carriers change in length or slide their tips.

In the absence of any nondegenerate straight interval in either full triple set, §2 forbids these tails. Hence there is zero escaping mass in either sign and exact affine balance by D3. The same conclusion follows if the total unweighted arclength of overlapping portions of distinct geometric carriers is finite, since it bounds this weight. No implication from finite **log-length** capacity alone is claimed: equal-length carriers can shift their endpoints and change the margins.

For a geometric sufficient bound on the weight, take overlapping intervals \(J,J'\) with overlap length \(b>0\) and maximal corresponding endpoint displacement \(h\), with endpoints ordered on the line. Then \(|m_J-m_{J'}|\le h\) and \(\min(m_J,m_{J'})\) is the distance to the nearer overlap endpoint. Splitting into points within \(h\) of the endpoints and the rest, integration of \(\min(1,\log(1+h/\min(m_J,m_{J'})))\) gives the upper bound \(2h[1+\log_+(b/(2h))]\) for \(h>0\), and zero for \(h=0\). Summing such bounds over carrier overlaps is one sufficient endpoint-capacity test. It allows many almost-coincident long intervals and counts their actual endpoint discrepancies.
