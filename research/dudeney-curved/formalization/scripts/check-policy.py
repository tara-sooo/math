import json, pathlib, re, subprocess, sys
root = pathlib.Path(__file__).resolve().parents[1]
# Token scan of first-party Lean files, excluding nested comments and strings.
# Not a substitute for transitive kernel axiom inspection.
def tokens(s):
    i = 0
    while i < len(s):
        if s.startswith('/-', i):
            depth = 1; i += 2
            while depth and i < len(s):
                if s.startswith('/-', i): depth += 1; i += 2
                elif s.startswith('-/', i): depth -= 1; i += 2
                else: i += 1
        elif s.startswith('--', i):
            j = s.find('\n', i); i = len(s) if j < 0 else j
        elif s[i] == '"':
            i += 1
            while i < len(s):
                if s[i] == '\\': i += 2
                elif s[i] == '"': i += 1; break
                else: i += 1
        else:
            m = re.match(r"[A-Za-z_][A-Za-z_0-9']*", s[i:])
            if m: yield m[0]; i += len(m[0])
            else: i += 1
for p in root.rglob('*.lean'):
    if '.lake' in p.parts: continue
    bad = set(tokens(p.read_text())) & {'sorry','admit','axiom','native_decide','implemented_by','unsafe','sorryAx','Lean_ofReduceBool','ofReduceBool'}
    if bad: raise SystemExit(f'{p}: forbidden tokens {bad}')
manifest = json.loads((root/'lake-manifest.json').read_text())
for p in manifest['packages']:
    loc = root / '.lake/packages' / p['name'].strip('«»')
    actual = subprocess.check_output(['git','-C',str(loc),'rev-parse','HEAD'], text=True).strip()
    if actual != p['rev']: raise SystemExit(f"{p['name']}: {actual} != {p['rev']}")
if len(sys.argv)>1:
    log = pathlib.Path(sys.argv[1]).read_text()
    expected = ['CurvedDudeney.dissection_iff','CurvedDudeney.exclude_three','CurvedDudeney.assemble','CurvedDudeney.assemble_arbitrary','Schoenflies.jordan_curve_theorem','Schoenflies.jordan_schoenflies_of_homeomorph','CurvedDudeney.Gamma.infinite','CurvedDudeney.Zeta.finite','CurvedDudeney.FiniteWitness.metric','CurvedDudeney.rawPairing_smoke','CurvedDudeney.rawPairing_rejectFixed','CurvedDudeney.rawDual_smoke']
    expected += ['CurvedDudeney.Eta.upper','CurvedDudeney.Alpha.smallExclusion','CurvedDudeney.sharedCheckerSound','CurvedDudeney.assemble_v2','CurvedDudeney.TaggedRewrite.erase','CurvedDudeney.GeneratorPlan.mem','CurvedDudeney.projection_contradiction_certified']
    expected += ["CurvedDudeney.Eta.jordan_dissection_volume","CurvedDudeney.Eta.squareSideRigidity","CurvedDudeney.Eta.smallScaleRigidity","CurvedDudeney.Alpha.diskEquivalence","CurvedDudeney.Alpha.actualIncidence_budget","CurvedDudeney.Alpha.allOwners_localSectors","CurvedDudeney.Beta.intervalGap_finite_of_transport","CurvedDudeney.Gamma.actual_cut_normals_impossible","CurvedDudeney.Delta.locked_bundle_survives","CurvedDudeney.Delta.cancel_actual_raw","CurvedDudeney.Epsilon.fastSharedCheckerSound","CurvedDudeney.Epsilon.hints7_checked","CurvedDudeney.Epsilon.hints8_checked","CurvedDudeney.Epsilon.hints9_checked","CurvedDudeney.Epsilon.fastProfiles_true_eq","CurvedDudeney.Epsilon.fastProfiles_false_eq","CurvedDudeney.Epsilon.fastBenchSmall","CurvedDudeney.Epsilon.fastBench0","CurvedDudeney.Zeta.certifiedEvent_of_passPaths","CurvedDudeney.BundledRewrite.erase","CurvedDudeney.PortInventory.marked_positive_even","CurvedDudeney.residual_misses_closed_unmarked","CurvedDudeney.finiteResidual_v4","CurvedDudeney.exclude_three_v4","CurvedDudeney.assemble_v4","CurvedDudeney.assemble_arbitrary_v4","CurvedDudeney.assemble_v4_with_rigidity","CurvedDudeney.certifiedEvent_v4"]
    expected += ["CurvedDudeney.Alpha.actualIncidence_cutExtraction","CurvedDudeney.Alpha.actualIncidenceGeometry_of_sectors","CurvedDudeney.Alpha.certifiedCutExtraction_of_sectors","CurvedDudeney.Delta.finite_jordan_partition","CurvedDudeney.Delta.ordinary_match_off_saturation","CurvedDudeney.Delta.finite_intrinsic_boundary_all","CurvedDudeney.Delta.whole_match_orderIso","CurvedDudeney.Delta.firstExit_whole_match_reversed"]
    expected += ["CurvedDudeney.certifiedPhysicalPhase_of_geometry","CurvedDudeney.PhysicalPhaseCertificate.direction","CurvedDudeney.certifiedEvent_from_physical"]
    expected += ["CurvedDudeney.Zeta.normalized_chord_direction","CurvedDudeney.Zeta.endpointChain_collinear","CurvedDudeney.Zeta.cancel_atom_twins","CurvedDudeney.Zeta.raw_to_retained","CurvedDudeney.Zeta.raw_to_exterior","CurvedDudeney.Zeta.chordSum_congruent","CurvedDudeney.Zeta.outerSum_contradiction","CurvedDudeney.Zeta.projection_contradiction_arcs","CurvedDudeney.Zeta.ArcPhase.same_group_pathHand","CurvedDudeney.Zeta.ArcPhase.chartLeafData","CurvedDudeney.Zeta.ArcPhase.PhysicalArcPhaseCertificate.direction","CurvedDudeney.certifiedEventArcs_of_physical","CurvedDudeney.certifiedEventArcs_of_geometry","CurvedDudeney.exclude_three_v5","CurvedDudeney.assemble_v5","CurvedDudeney.assemble_arbitrary_v5","CurvedDudeney.assemble_v5_with_rigidity"]
    expected += ["CurvedDudeney.Delta.leafFreeArcOrbit_closedSlot","CurvedDudeney.Delta.arc_walk_component","CurvedDudeney.Delta.arcComponentRank_eq","CurvedDudeney.Delta.residualArc_leafFree","CurvedDudeney.Delta.arc_zeroAlongEdge_of_leafTrees","CurvedDudeney.Delta.allSelected_of_allTreeArcs","CurvedDudeney.Delta.rank_visible_arcs"]
    expected += ['CurvedDudeney.certifiedArcDiagram_of_partition']
    expected += ["CurvedDudeney.EnumerationFree.component_balance","CurvedDudeney.EnumerationFree.component_degree_sum","CurvedDudeney.EnumerationFree.leaf_excess_identity","CurvedDudeney.EnumerationFree.universal_angle_charge","CurvedDudeney.EnumerationFree.dudeney_angle_charge","CurvedDudeney.EnumerationFree.six_or_seven","CurvedDudeney.EnumerationFree.paired_card_even","CurvedDudeney.EnumerationFree.finite_vector_completeness","CurvedDudeney.EnumerationFree.separate_finite_system","CurvedDudeney.EnumerationFree.scale_not_realCyclotomic","CurvedDudeney.EnumerationFree.side_det_telescope","CurvedDudeney.EnumerationFree.syncPartner_involutive","CurvedDudeney.EnumerationFree.syncPartner_ne","CurvedDudeney.EnumerationFree.exterior_six_or_seven","CurvedDudeney.EnumerationFree.corner_universal_charge","CurvedDudeney.EnumerationFree.heis_commutator","CurvedDudeney.EnumerationFree.word_heis_commutator","CurvedDudeney.EnumerationFree.independent_bridge","CurvedDudeney.EnumerationFree.strip_relation","CurvedDudeney.EnumerationFree.detSum_closed_affine","CurvedDudeney.EnumerationFree.collapsedSides_area","CurvedDudeney.EnumerationFree.first_area_from_actual_system", "CurvedDudeney.EnumerationFree.first_area_from_system","CurvedDudeney.EnumerationFree.vector_exactness","CurvedDudeney.EnumerationFree.second_area_from_system","CurvedDudeney.EnumerationFree.endpoint_type_even","CurvedDudeney.EnumerationFree.angle_parity","CurvedDudeney.EnumerationFree.preserving_count_middle","CurvedDudeney.EnumerationFree.halfTurn_tip_parity","CurvedDudeney.EnumerationFree.finite_contradiction","CurvedDudeney.EnumerationFree.exclude_three_enumerationFree","CurvedDudeney.EnumerationFree.assemble_enumerationFree","CurvedDudeney.EnumerationFree.assemble_arbitrary_enumerationFree","CurvedDudeney.EnumerationFree.assemble_enumerationFree_with_rigidity"]
    expected += [
        'CurvedDudeney.Beta.certifiedSkeleton',
        'CurvedDudeney.Beta.finiteClosureGaps',
        'CurvedDudeney.Beta.closureDecomposition',
        'CurvedDudeney.Beta.residualPorts_count',
        'CurvedDudeney.Beta.residualAdded_pos_of_infinite',
        'CurvedDudeney.Beta.certifiedWholeArcPartition',
        'CurvedDudeney.Gamma.certifiedSevenRigidity',
    ]
    if not re.search(r'FIRST_PARTY_AXIOM_AUDIT_OK: [1-9][0-9]* declarations', log):
        raise SystemExit('missing first-party declaration audit')
    allowed = {'propext','Classical.choice','Quot.sound'}
    for name in expected:
        m = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", log)
        if m:
            bad = {x.strip() for x in m[1].split(',') if x.strip()} - allowed
            if bad: raise SystemExit(f'{name}: {bad}')
        elif f"'{name}' does not depend on any axioms" not in log:
            raise SystemExit(f'missing audit: {name}')
print('policy checks passed')
