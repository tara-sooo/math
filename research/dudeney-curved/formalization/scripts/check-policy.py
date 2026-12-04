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
    expected += ["CurvedDudeney.Gamma.degree_excess","CurvedDudeney.Gamma.degree_two_whole","CurvedDudeney.Gamma.actual_word_exists","CurvedDudeney.Gamma.ordered_return_words_even","CurvedDudeney.Gamma.arc_self_isometry_square","CurvedDudeney.Gamma.ordered_return_swapped","CurvedDudeney.Gamma.internal_gap_two_distinct_charges","CurvedDudeney.Gamma.actual_normal_crossing","CurvedDudeney.Gamma.actual_distinct_cut_normals_impossible"]
    expected += ["CurvedDudeney.Gamma.suppression_path_image","CurvedDudeney.Gamma.circular_of_branch_vertices","CurvedDudeney.Gamma.motionDet_trans","CurvedDudeney.Gamma.word_det","CurvedDudeney.Gamma.ordered_return_det_word","CurvedDudeney.Gamma.isometry_rotation_form","CurvedDudeney.Gamma.reflection_square_of_fixed","CurvedDudeney.Gamma.ordered_return_not_two_translations","CurvedDudeney.Gamma.ordered_swapped_endpoints","CurvedDudeney.Gamma.circular_of_increasing_ordered_return"]
    expected += ["CurvedDudeney.Gamma.arc_no_three_arms","CurvedDudeney.Gamma.arc_two_arms_not_endpoint","CurvedDudeney.Gamma.normal_segment_point_open","CurvedDudeney.Gamma.actual_cut_normals_impossible"]
    expected += ["CurvedDudeney.Gamma.hitTimes_complete","CurvedDudeney.Gamma.rootVisitTimes_of_phaseDense","CurvedDudeney.Gamma.actual_first_return_words","CurvedDudeney.Gamma.branchParameterOfExchange_order","CurvedDudeney.Gamma.branchParameterOfExchange_actual"]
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
