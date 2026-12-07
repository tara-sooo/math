# γ — v6 actual finite synchronization / exterior / corner graph

2026-12-07 JST. Work branch: `research/dudeney-curved-formalization-v6-gamma`.
Fixed v6 base: `3ddf1c523f5dfb93fac3f038b72909775ff32b9e`.
Fixed paper: `6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f`,
`research/dudeney-curved/enumeration-free-independent` (COMPRESSED-PROOF.md,
AUDIT.md, LEAN-PLAN.md). Role specification: base docs/ROLES.md.

## Inherited, verified input

The common base passed [run 47786159983/job 146516779375](https://github.com/tara-sooo/math/actions/runs/47786159983/job/146516779375):
8846 assembly jobs, 8878 v6 integration jobs, 8924 full build jobs,
940 enumeration-free dependency declarations and 7522 first-party
axiom-audited declarations. The v5 integration manifest binds:
- α: 3282d4fd15dddb7291a34d745aec61ff16330467 (run 47756165879);
- β: 6cd303d164d80e54d566c43c899fbc0b45acf782 (run 47755885445);
- γ: ca9ba14b1cd61ccdf37f87699cf0ee0dbe5eca2e (run 47755297145);
- η: 773f2e92b1318832617431f3dd4c913473605937 (run 47764497930).

v5 γ's four proof modules passed all 8840 jobs and transitive audits.
No inherited role source is edited. Common Lean v4.32.2, Mathlib and
Schoenflies pins and existing provider types are preserved.

## New actual seven-rigidity proof

`CurvedDudeney/Gamma/EnumerationFree/ActualRigidity.lean` (code
`d214c66aea4f5b7c11e6d37eed8486bd7d085e64`) introduces the exact
`Gamma.certifiedSevenRigidity : EF.CertifiedSevenRigidity` theorem
as a proof source, with no extra premises beyond the actual instance.

1. From SynchronizedIncidence.allSites and siteEq, the physical site
   map is injective; from endpoints and allOwners, the full corner
   multigraph degree equals the number of distinct physical owners.
   This counts edges, rather than deduplicating pairs of sites.
2. A degree-three site is a true physical triple (inside or double
   exterior). It injects into Eta.tripleSitesAt. Summing actual
   component fibres counts every degree-three site once, including
   those in invisible components. Exterior junction start flags
   inject into J.junctions by vertexInjective. Therefore
   Eta.junction_triple_budget yields the exact global branch bound
   needed by seven_rigidity_of_branch_bound. No equality between
   external counts and actual junction counts needs to be assumed.
3. ExteriorData.sideExact and sideSum give the unique interval and
   its full length when sideDegree=1. The actual physical start/end
   flags lie on the specified polygon row by arc endpoint provenance.
   Eta.interval_diameter_eq then identifies both corners of a full
   square side, independent of orientation. For two consecutive
   full rows, their common tip is a start flag or the next interval's
   start flag. splitS=0 excludes a true junction there, so both
   intervals' actual owners agree. Their other tips are at diagonal
   distance; Eta.noOppositeSquareCorners gives False.
4. The v5 seven_rigidity_of_branch_bound theorem now receives both
   formerly missing facts from the actual synchronized data and
   IncidenceGeometry, not as new provider hypotheses.

Reusable geometric lemmas: synchronized_sitePoint_injective,
synchronized_degree_eq_owners, synchronized_branch_triple,
synchronized_branch_count_le, corner_branch_total,
exterior_junction_count_le, actual_corner_branch_budget,
synchronized_endpoint_mem, exterior_endpoints_mem,
exterior_endpoints_on_row, exterior_single_side,
square_row_full_corner, full_square_side_corners,
unsplit_square_tip_not_junction, unsplit_square_tip_owner_unique,
adjacent_square_rows, unsplit_no_consecutive_full_square.

These are endpoint and row provenance, not an assumption that remote
chords equal local tangents of curved arcs.

## New synchronization reductions (proof sources, CI pending)

- `CarrierOverlap.lean` (dcd3005aea2f31e8bab3a35c9f391c071ea6886e):
  construct an intrinsic boundary point from each open selected carrier;
  owner and placed point determine the carrier state by disjoint open
  interiors and injective placement motion. At a regular state there
  are at most two actual owners; hence physical overlap has at most
  one partner. Regularity is invariant under overlap. With explicit
  regular overlap existence, carrierIOf is an involution and its fixed
  states are exactly pass or exterior. With terminal overlap exclusion
  it identifies every overlap link exactly.
- `TerminalPairing.lean` (f601ae020bec3d85e3c173519a211c27e41f5511):
  use only the finite saturated union of first-stop paths. Its fixed
  terminals are their endpoints, and the forced stopping length
  determines a fixed-point-free involution. Each non-seed terminal
  pairs with a seed, giving the bound and parity by injection and
  evenness of the terminal set. The adapter passCuts_of_firstStops
  constructs the exact shared PassCuts W with cut closure, itinerary
  simplicity, exterior bound and parity, conditional on the actual
  geometric pass set/bound, regular overlap existence, terminal
  overlap exclusion and finite first-stop witnesses.
  No finiteness assumption on the ambient carrier state space is used.
  These are conditional reductions, not certifiedSynchronization.

## Remaining provider obligations

- certifiedSynchronization: v5 first-stop simplicity, closure and
  itinerary adapter retained. Need ordinary overlap existence on
  open selected carriers (maximality and actual local matching),
  absence of terminal overlap, finite first stops at every pass
  using length packing and exclusion of the two infinite paths,
  actual score/pass bound, and actual cut-induced
  partition with residual arcs unchanged. Need true sector and
  orientation construction from α. Do not apply finite-state
  firstStop_nonempty to the continuous carrier state space.
- certifiedExterior: actual endpoint membership and full-side
  extraction supplied given ExteriorData; still construct the
  complete exterior cycle/side order, endpoint flags, lengths,
  actual matching, cross pair and budget. η's square junction
  theorem helps in the tight pass case.
- certifiedCornerRanks: physical owner/degree correspondence and
  branch budget supplied given actual synchronized/exterior data.
  Need actual finite connected component quotient, E−V+1 and
  angle/leaf balance, T-tip concentration, high-rank exclusion by
  actual inward normals, Y tree, exact tree count. Preserve
  parallel edges and invisible rank-one components.
- certifiedSevenRigidity: exact provider proof source supplied as
  described above; compilation and audits are pending at this
  checkpoint. No additional provider hypothesis was introduced.

No common API change proposed. Dependencies flow through existing
Gamma.SevenRigidity and Eta.Terminal, not the v6 assembly root.
The old finite profile enumeration is not invoked by the new proofs.

## Dedicated verification

`.github/workflows/dudeney-curved-formalization-v6-gamma.yml`
(code commit `2dcff255d07814e404a046584aa6d586f03b9147`).
Pin, inherited v6 snapshot and source-policy checks, explicit build
of ActualRigidity and TerminalPairing (which imports CarrierOverlap
and PassPaths), AuditV6.lean with exact provider
type check, proof dependency traversal from the new provider and
other γ lemmas (including required actual eta dependencies), and
transitive first-party axiom audit; also the shared assembly audit.
Only propext, Classical.choice, Quot.sound allowed. No relaxation
of warningAsError or source policy.

[Run 47799100216/job 146560263766](https://github.com/tara-sooo/math/actions/runs/47799100216/job/146560263766):
fixed dependency retrieval, pin / v6 snapshot / source policy passed;
8860 of 8861 build jobs completed before ActualRigidity failed.
Errors were the exterior triple cardinal expression (let-bound x
versus its expanded projection), unqualified Eta.point / point_zero /
point_one and dependent simplification diagnostics in adjacent rows.
All reported locations were addressed in
8d03c9cc15bd52c943969334349d5635fd839c49. This is a repair attempt,
not yet a successful build. Intermediate runs were superseded by
the synchronization module additions.

[Run 47802006460/job 146570258551](https://github.com/tara-sooo/math/actions/runs/47802006460/job/146570258551)
passed fixed dependency, v6 snapshot and source-policy checks and built
CarrierOverlap (8861/8863). ActualRigidity failed only on eight goals
s = equalAreaSide in adjacent_square_rows, and TerminalPairing failed
on two ambiguously inferred Subtype.val congruences in terminal_count.
The previous triple-count and coordinate namespace errors are resolved.
Repairs: 178375d3dcb2070d4c581726978bfacae9067464 (explicitly unfold s
in the eight remaining goals), and 180d23e8815f678c77f9458dab17e7f54bf20a8e
(explicitly typed projections from the seed and terminal subtypes).
The theorem statements and hypotheses are unchanged. Exact remote
readback of both repaired files passed.

Latest code: 180d23e8815f678c77f9458dab17e7f54bf20a8e.
[Run 47804730080/job 146579620276](https://github.com/tara-sooo/math/actions/runs/47804730080/job/146579620276)
is in progress at this checkpoint. New-provider and combined audits
remain pending.
Local environment has no Lean/Lake and no direct GitHub DNS; no local
kernel result is claimed. All new remote source reads matched exact
writes. The v6 base success is not a success for the new proof sources.
