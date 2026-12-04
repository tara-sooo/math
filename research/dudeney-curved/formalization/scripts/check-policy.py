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
    expected += ['CurvedDudeney.Alpha.sourceTriples_le_one','CurvedDudeney.Alpha.actualIncidence_cutExtraction','CurvedDudeney.Alpha.actualIncidenceGeometry_of_sectors','CurvedDudeney.Alpha.outer_owner_count','CurvedDudeney.Alpha.actualIncidence_budget','CurvedDudeney.Alpha.interiorTriple_iff_secondEndpoint','CurvedDudeney.Alpha.boundaryGerms_exists','CurvedDudeney.Alpha.boundaryGerms_firstExits','CurvedDudeney.Alpha.actualTwoCuts','CurvedDudeney.Alpha.actualMarkFinset_exact','CurvedDudeney.Alpha.actualTripleFinset_card_le_two','CurvedDudeney.Alpha.ordinary_boundary_agreement','CurvedDudeney.Alpha.finite_exteriorJunctions','CurvedDudeney.Alpha.finite_interiorTriples','CurvedDudeney.Alpha.firstExit_exists','CurvedDudeney.Alpha.motionFirstExit','CurvedDudeney.Alpha.localUnique_of_markExact','CurvedDudeney.Alpha.twoCuts_of_partition','CurvedDudeney.Alpha.firstSplit_of_partition','CurvedDudeney.Alpha.diskEquivalence','CurvedDudeney.Alpha.ball_subset_range_of_boundary_fixed','CurvedDudeney.Alpha.arbitrary_crosscut_regions','CurvedDudeney.Alpha.split_of_crosscut']
    expected += ["CurvedDudeney.Alpha.exitAngle_exists","CurvedDudeney.Alpha.localSector_of_exits","CurvedDudeney.Alpha.motionDet_sign","CurvedDudeney.Alpha.motion_exitDet","CurvedDudeney.Alpha.motion_reversed_exitDet","CurvedDudeney.Alpha.firstExit_sameGerm"]
    expected += ["CurvedDudeney.Alpha.sameGerm_of_local_subset","CurvedDudeney.Alpha.sameGerm_of_local_boundary","CurvedDudeney.Alpha.interior_boundary_other_owner","CurvedDudeney.Alpha.actualMarks_isolated"]
    expected += ["CurvedDudeney.Alpha.arcPrefix_extend_closed","CurvedDudeney.Alpha.actualGerm_neighbor","CurvedDudeney.Alpha.actualGerm_partner","CurvedDudeney.Alpha.allOwners_localSectors"]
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
