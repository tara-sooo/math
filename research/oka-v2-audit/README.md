# Oka v2 independent dissection audit

2026-12-04 JST. Scope: Shunnosuke Oka, reports 27 and 28 v2, on a reflection-inclusive common dissection of an equilateral triangle and square into at most three ordinary finite polygonal pieces with connected interiors. This is an independent review, not a claim of priority, a new solution, or a completed formal proof.

## Pinned inputs

- Report 27 v2: https://doi.org/10.5281/zenodo.24825873 ; PDF MD5 0da7b204760fc89e942a46faa50580b8 (uploaded original).
- Report 28 v2, supplementary integration: https://doi.org/10.5281/zenodo.24826794 ; PDF MD5 5f61251e52677d303dfef9ee5179f6b0 (uploaded original, agrees with Zenodo metadata).
- Report 28 accompanying archive: same record, file 第28報（第2版）：再計算用付属資料.zip, MD5 dfb4dad57bbad7f1853acb43873437ab. Both records designate CC BY 4.0, https://creativecommons.org/licenses/by/4.0/. Third-party works inside the archive retain their respective rights. We do not redistribute the archive or original code here. The verifiers download or read the pinned archive as input data only and do not run its code.
- Earlier reports and original Demaine–Kamata–Uehara paper are references, not automatically verified.

## Full series corpus

`download_corpus.py` obtains all files from the explicit 30 versioned Zenodo records (28 reports plus second editions of 27 and 28). It does not infer record IDs from their numeric order or follow "latest" aliases. The record list is from the description of report 28 v2. Each record has its own directory, with the original filenames, complete `record.json`, and an overall manifest. All files are verified against Zenodo's checksum/size and the committed `corpus-manifest.json` (SHA-256); a valid cached file is reused on reruns. The corpus and any generated combined ZIP are local inputs, not committed third-party copies.

```sh
python3 download_corpus.py --bundle oka-series.zip
python3 download_corpus.py --verify-only
```

Executed 2026-12-04: all 30 records, 42 source files (30 PDFs, 12 ZIPs), 12,946,232 bytes; no missing files or checksum discrepancies. All 30 record metadata entries designate CC BY 4.0; individual third-party rights are not independently audited. Report 25's ZIP filename ends with U+2060 (word joiner); the exact name is preserved and only the extension count normalizes it. The combined archive was created and passed CRC verification, with 73 entries (42 files + 30 metadata JSONs + one manifest), 12,462,252 bytes. Offline verification against the committed pin passed. See `corpus-run.json`. No upstream code was executed. Python 3.9+ (uses Path.is_relative_to).

## Reproduce

Python 3 standard library, no external packages. From this directory:

```sh
python3 audit_c3.py
python3 audit_a5_terminal.py
# Alternatively pass the local path of the exact pinned supplementary ZIP to each.
```

Both programs check the input MD5. Run without Python -O (assertions enabled). Results saved as c3-result.json and a5-terminal-result.json. Source and result were committed and exact remote readback was checked. Both computations actually ran in an isolated Python execution environment; CLI wrappers were adapted for that environment, and the A5 shared URL/MD5 import was substituted by identical values.

## Round 2: physical entrance and route review

See [round-02-paper-audit.md](round-02-paper-audit.md) for independent arguments for the general reduction, C3 physical entrance/terminal links, and 17 direct profiles. Run `node audit_type_inventory.js` for independent skeleton multigraph generation, owner-slot orbits, symbolic angle cells and integer-grid cross-check, and true-component resource allocations. The [result](type-inventory-result.json) records 11 skeletons, exact 5/44 named chart matches, 52 exact pairs (36/13/3 flats), 540 resource allocations (72 rank>=2, 24 cyclic Y, disjoint), and chart checks. Source/result were executed and remotely read back.

Paper-route reviewed: 29/52 (C3 12, direct 17 including one-flat D1xD6). Remaining 23 routes include A5 (terminal predicates only), C2 six, F1xD5, E1xC1, 12 other one-flat and 2 other two-flat profiles. "Paper-route reviewed" is a mathematical review outcome, not Lean certification. No decisive gap found in these reviewed routes; full theorem still not certified. This supersedes the earlier initial-state review counts below. The whole historical corpus is pinned, but not every older report has been line-by-line audited.

## Round 3: difficult routes

See [round-03-hard-routes.md](round-03-hard-routes.md) for the geometric bridges and reproducible checks. Seven further paper routes reviewed: D1xA4, D3xA6 (C2 lens), D1xA3, D2xB2, D2xA5 (all two-flat), and D2xE2, D2xE4 (one-flat). Cumulative paper-route review 36/52; formal certification 0/52. The new computations matched all relevant archived key sets and terminal conditions, with the physical implications reviewed separately.

- C2: [relaxed keys](c2-relaxed-result.json), [tree fixtures](c2-fixtures-result.json), [continuous interval leaves](c2-lens-result.json).
- A5: [full orbit census](a5-coverage-result.json), [B2/A5 phase charts](two-flat-phase-result.json).
- B2: [both mode key sets](b2-coverage-result.json).
- A3: [both mode key sets and affine width checks](a3-width-result.json).
- E2/E4: [all 624 keys and terminal predicates](e24-result.json).

The Python checkers accept the pinned report-28 supplement ZIP path (see their command-line entry points). The JS checkers accept the relevant archived input data files; their input formats and source/result commit pins are documented in the round-03 note and code. No author executable was run in this round. The previous A5 terminal-only status is superseded.

## Evidence levels

- **Enumerated**: all finite records generated independently under the specified finite-model premises, exact key-set comparison.
- **Terminal checked**: independently checked predicates for all supplied keys; upstream completeness may remain open.
- **Paper audit**: reasoning checked on paper, distinct from execution and Lean kernel checking.
- **Pending**: no independent verification recorded; not evidence of an error.
- A finite model being exhausted does not prove a geometric dissection maps into it. A complete row needs the physical entrance, every pruning implication, and all terminal hypotheses. No row or main theorem is certified at this point.

## Initial results

C3 (report 28 §4.2 and appendix A): independent rational RREF for length consistency, exact sign in Q(a), 24-flag union-find, component partitions and 72 residue choices. 124,740 unsigned matchings across 12 charts, 21,564 consistent, 13,212 fixed-positive, 845,568 signed, 487,464 apex contour, 3,128 component gate; exact equality of all 24 archived sets (2,816 field and 312 forest). All forest keys have two visible contours containing 2+4 or 3+3 genuine leaves (168 and 144). Physical C3 entry and F00/F01 arguments still require a complete cross-check, not merely numerical agreement.

D2xA5 (report 28 §6.3 and appendix E): 868 distinct archived signed keys; independent tests confirm 446 forest contours with 2+2+3 leaves and all T leaves together, 401 grounded keys with both long sides exterior-mated, unit absolute minor and no constant residue, 21 cyclic keys with same-side half-turn pair and rank 4. This does not regenerate all 868 keys from the 4,941 accepted partial groups.

Earlier conversational claims without retained executable records are not counted as verified here.

## Mathematical review of report 27 §§7–8

F01: with the actual owner matrices and inserted subdivision directions over a common real cyclotomic field K containing sqrt(3), a=3^(1/4) is not in K (Eisenstein and nonnormal Q(a), since subfields of abelian Galois extensions are normal). The K-linear projection f(1)=0, f(a)=1 is well defined on the finite span of coordinates, translations and required scalar subdivision parameters. It intertwines each owner map's linear part. Translated shoelace terms telescope; reversed boundary order cancels determinant -1. Subdivision on a K-directed line contributes zero additional determinant after projection. Complete seams cancel without a direction hypothesis. Hence 0=1. The conditional argument is sound on its stated premises. It does not independently establish those premises for any specific row.

F00: with all actual terminal flags in true tree components, open C/I paths lift both ends to trees; closed paths lift both ends to nonempty nonbacktracking closed walks and hence non-trees. This uses the original side incidences, not compressed contour rank. Tree membership is constant along every side and corner, so a T apex anchor and a single Jordan boundary per owner propagate to all T corners and via congruence to S. Leaf elimination yields angles in pi/6 Z; T anchors and S positive-length owner contacts yield the corresponding direction grid. Thus F01 applies. The argument is conditional on the real flag construction and the terminal-tree hypothesis. These dependencies are tracked separately.

C3 forest: under the true inventory (6 leaves, 2 trivalent vertices), the component Y containing all three T leaves is a tree by l=2+b-2 beta. A tree has one ribbon contour, so the second visible contour belongs to a different component. Since all six leaves lie on these two contours, summing the identity forces both components to be trees. Thus every terminal flag enters F00; invisible cycles are not ruled out until F00. This reasoning is contingent on actual port/flag and inventory supply; it is not an inference from arbitrary abstract keys.

## Round 4: all remaining routes and dependency audit

See [round-04-review.md](round-04-review.md), [ledger.json](ledger.json), and [round4-final-result.json](round4-final-result.json). Cumulative **52/52 paper-route reviews; 0/52 formal certifications**. Some historical upstream calculations were replayed, rather than independently implemented. The original 302-node graph has 297 reachable nodes and no declared dangling IDs or cycles. Two omitted field-forward dependencies in the C2 lens cover nodes have been identified and a proposed correction tested. All 529 indexed source files match byte length, SHA-256 and Git blob hash. The bundled historical completion ledger still says NOT PASS; no independent formal certification is inferred. No decisive mathematical defect identified in the reviewed routes.

Remaining higher-assurance tasks: independently reimplement all historical upstream filters, cross-check every reachable proof lemma at the fixed version, formalize actual geometric interfaces and terminal implications in Lean. The cited no-reflection theorem's statement was checked but the theorem was not independently reproved. No changes to main, existing Dudeney research branches, or Lean workflows.
