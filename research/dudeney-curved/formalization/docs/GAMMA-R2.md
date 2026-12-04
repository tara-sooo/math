# γ second-round checkpoint

Fixed base 952f0374fccf760e4f55b4827eb86d8782cd85cc. Implementation: Gamma/RoundTwoImpl.lean, imported explicitly by the mandatory Audit.lean; dedicated CI builds the module. No change to Statement, geometry contracts or locked dependencies.

Implemented here:
- incident flags, degree lower bound, handshake, excess and degree upper bound, whole attachments at degree two, actual whole-destination transport;
- actual tail links and arbitrary finite words of the original ray, phase parity, even return words;
- compact arc chart and order-at-most-two stabilizer; same-order exchange cuts coincide and simple return forces the two ordered partitions to be swapped;
- exact two internal gap representatives, distinct actual marked charges;
- length-a inward normals in actual triangle coordinates: derive endpoint bounds from containment, intersection strictly inside both intervals, contradiction for seams lying on the first cut and the open second cut.

Remaining: construct maximal degree-two paths and compose maps, classify actual reduced bouquet/theta/dumbbell, exclude periodic reduced cases and construct OrderedRootReturn from CoreGeometry. Exclude one/both reversed swapped returns (including inducing termination), identify determinant sign and eliminate translations. Complete the active-triple smoothness and actual limiting angle component graph, track endpoint paths, exclude opposite square corners, extract the perpendicular seams with all provenance. The present crossing adapter covers the distinct-cut case; same-cut and reversed assignment need proof. Neither target provider CertifiedCircularity nor CertifiedTerminal is claimed. Shared structures are inputs, not substitute assumptions of either target.

Additional source: suppression_path_image (composed original band transport through a certified degree-two path), circular_of_branch_vertices, motionDet_trans/word_det, isometry_rotation_form/reflection_square_of_fixed. ExchangeR2.lean adds exclusion of translations via boundedness/collinearity and a straight subarc of the exact root, ordered swapped endpoint identities, and circular_of_increasing_ordered_return with explicit branch order/determinant proofs. The actual construction of maximal paths and ordered root returns and exclusion of reversing returns remain open. All source declarations are mandatory CI/audit inputs; build status is recorded separately.

TerminalR2.lean: arc parameter inverse and intermediate value prove no three arms and no two arms at an endpoint. This handles same-cut and both distinct-cut assignments of the two full normals, without assuming crossing points avoid the endpoints. Extraction of the actual normal seams (including their cut assignments and side normalization) from the active-triple/angle/endpoint graph remains open.

Continuation: RootTimesR2.lean implements least-hit enumeration with completeness, injectivity and dense tails at the exact owner/phase/root when RootPhaseDense is given; actual_first_return_words supplies original consecutive words and even length without assuming two fixed words. branchParameterOfExchange constructs the ordered parameter equivalence from the exact branch image, rather than asking Beta for this field. RootPhaseDense is an explicit local proof argument/proposed additional handoff, not a modification of CoreGeometry or a proved consequence of it. Remaining recurrence work: derive a suitable phase-dense root, classify reduced paths, prove fixed two words and complete ordered split/trace/reachability. No provider claimed. Verification pending.
