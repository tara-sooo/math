# Alpha round-two handoff

Base: `952f0374fccf760e4f55b4827eb86d8782cd85cc`; branch `research/dudeney-curved-formalization-r2-alpha`. Statement, common definitions and dependency pins are unchanged. Area rigidity belongs to eta.

## Verified results (continuation)

- [CI 47350025373](https://github.com/tara-sooo/math/actions/runs/47350025373), commit `36acba49d585ebc47eeec9e4bf64033b74de4a45`: complete policy and transitive audit (2,981 first-party declarations), including arbitrary-crosscut results.
- [CI 47357010129](https://github.com/tara-sooo/math/actions/runs/47357010129): Disk, Local, RoundTwoImpl, Extraction compiled; `diskEquivalence`, `ball_subset_range_of_boundary_fixed`, `firstSplit_of_partition`, `twoCuts_of_partition` have exactly propext, Classical.choice, Quot.sound.
- [CI 47363661997](https://github.com/tara-sooo/math/actions/runs/47363661997): Contacts and Marks compiled after explicit finite endpoint set fix. Named standard-axiom checks subsequently passed in 47366862348.
- [CI 47366862348](https://github.com/tara-sooo/math/actions/runs/47366862348): Angles compiled; `exitAngle_exists`, `localSector_of_exits`, `motionDet_sign`, `motion_exitDet`, `motion_reversed_exitDet`, `firstExit_sameGerm` all have exactly the standard three axioms.
- [CI 47366993456](https://github.com/tara-sooo/math/actions/runs/47366993456): Germs and GermMatch compiled. Named checks for `boundaryGerms_exists`, `boundaryGerms_firstExits`, `sameGerm_of_local_subset`, `sameGerm_of_local_boundary`, `interior_boundary_other_owner`, `actualMarks_isolated`, `actualGerm_neighbor`, `actualGerm_partner`, `allOwners_localSectors`, `outer_owner_count`, `interiorTriple_iff_secondEndpoint` have exactly the standard three axioms. The run failed in Budget, not in these modules.
- [CI 47369053960](https://github.com/tara-sooo/math/actions/runs/47369053960), checkpoint `4cbe7546f8fcdeab26a2ee04cce6e8eeb5a742a5`: Budget compiled, with `actualIncidence_budget`, `outer_owner_count` and `interiorTriple_iff_secondEndpoint` depending only on the standard three axioms. All ten added modules other than Incidence compiled. Incidence failed implicit dissection/placement inference at fixed polygon types. Fixed the reported calls by explicit `(D := D) (c := .source/.target)` arguments and made finite corner selection classical in `d6213152721202459eb88883a0568c6ef395feb8`. [CI 47370919542](https://github.com/tara-sooo/math/actions/runs/47370919542) is in progress. Full Incidence compilation and transitive audit have not yet passed.

## Module contents

- `Alpha/RoundTwoImpl.lean`: arbitrary crosscut straightening, upstream polygonal theorem and inverse transport; actual Split construction.
- `Alpha/Disk.lean`: both directions of JordanDiskEquivalence, relative Schönflies and circle covering-space argument.
- `Alpha/Extraction.lean`: first and second crosscuts from actual three-piece partition.
- `Alpha/Local.lean`: actual boundary transport, local uniqueness, first-exit existence, uniqueness and equivariance.
- `Alpha/Contacts.lean` and `Alpha/Marks.lean`: exact intersections, finite physical junction/triple sets, actual intrinsic marks and both placements' TwoCuts.
- `Alpha/Germs.lean`: compact actual germ pair exhausting the local boundary; distinct first exits.
- `Alpha/Angles.lean`: strictly positive angle less than a turn via complex argument, actual cosine/sine, orthogonal determinant and reversal law, equality of first exits for equal germs.
- `Alpha/GermMatch.lean`: local inclusion implies equal embedded germ, actual outer/other-owner classification, finite mark isolation, local matching to either germ of an actual other owner, uniform radius for all owners' individual sectors.
- `Alpha/Budget.lean`: exact endpoint-occurrence budget, exterior and interior junctions. Independently imports Marks.
- `Alpha/Incidence.lean`: triangle corner owners and source triple bound, actualIncidence, legacy actualIncidence_cutExtraction, actualIncidenceGeometry_of_sectors (explicit remaining sector input).

The dedicated CI builds Incidence and GermMatch, and Audit.lean imports both. All named checks and the module-index based transitive audit remain mandatory. No proof-hole commands, independent axiom declarations or native decision proofs introduced. Failed elaboration can emit sorryAx in a rejected declaration; that is not a verified theorem.

## Remaining local planar-star theorem

The exact missing proposition is the sectors field of IncidenceGeometry:

```lean
theorem localSectorFamily (D : Three) (c : Placement) (x : Plane)
    (h : (actualOwners D c x).Nonempty) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
      Nonempty (SectorFamily D c x r)
```

This is a target signature, not a declaration in Lean. The verified component lemmas do not yet choose coherent positive traversal. In particular allOwners_localSectors supplies a function of LocalSector records, not a SectorFamily. Need to prove that the germ links form one cycle (outer face included) by the two-cut subdivision argument, and match the local interior sides to the consecutive first-exit arcs. One method: truncate both germs at their first exits and concatenate as a disk crosscut; exclude later portions in a smaller neighborhood; use a local Jordan chart to label the sides; apply arbitrary_crosscut_regions to identify the selected circle arc. Other germ exits cannot lie inside that selected arc. Sum the positively selected angular intervals, with the exterior sector omitted at polygon boundary, and choose matching opposite traversals. See paper proof-compression/round-02-two-crosscuts.md §1.3, §2.3, §7.1.

After localSectorFamily, instantiate actualIncidenceGeometry_of_sectors using actualTwoCuts for both placements to construct the unconditional `Alpha.certifiedCutExtraction : CertifiedCutExtraction`. No unconditional certifiedCutExtraction has been supplied. The global positive boundary traversal argument in §2.3 also remains distinct from the already verified determinant law.
