# ζ — exterior endpoints and structural exclusions (v5)

Status: **partial implementation**, 2026-12-07 (JST).
Base: `1c62850814f7c3e4ee95d5e7e7353588159b62f1`.
Paper: `6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f`, COMPRESSED-PROOF §§6–9, AUDIT, LEAN-PLAN.
Branch: `research/dudeney-curved-formalization-v5-zeta`.

## Implemented proof scripts

All statements use the actual EF instance or abstract algebra, not a finite-model catalogue. Source files have been committed and read back. Kernel verification is tracked separately below.

* `EndpointCycles.lean` (8fa06b2): actual mate permutation and σπ; identify endpoint relation/classes with permutation cycles in the preserving case; singleton/adjacent-pair equivalence, disjoint singleton pairs (explicit no-two-cycle hypothesis), odd endpoint-type obstruction, subset and full-side length bounds, impossibility of pairing a full side to a proper interval on a side of the same demand.
* `Mixed.lean` (2e131cf): factor any abelian character of the free group through integral abelianization; conjugation invariance and cancellation of doubling in ℤ²; exclude all-disk and single-Möbius complementary configurations using actual StripWords, evenAbelian and parity character; derive m ≤ c+2 and equality given the separate geometric upper bound.
* `Terminal.lean` (6e60046): singleton class counts, flatness and exceptional membership from half-turn residue; if two distinct singleton classes exhaust the exceptional classes, determine their corner component's exterior vertex set exactly; exclude two original singleton flats on the same polygon by leaf and charge equations. Construct TerminalData from its remaining two explicit fields.
* `SideBalance.lean` (fb2c2fc): sums over actual interval occurrences and the mate involution; bipartite balance of length demands and separate equality of triangle/square counts via scalar separation and the existing cyclotomic field theorem; 1<a<2; two complete square sides cannot pair into one triangle side; positive triangle demand and the middle-cross residual triangle contradiction.

## Provider obligations

| Provider required by ROLES.md | Status |
| --- | --- |
| certifiedMixedInfinite | Partial: lower bound on c from strip words and parity character proved in script; geometric deficit upper bound, equality-case reflection fixed-side length contradiction remain. |
| certifiedPreservingCount | Partial: actual endpoint classes identified with σπ cycles; cycle-count upper bound and equality localization remain. |
| certifiedMaximalCountExclusion | Open: localized extremal pairing and charge/length contradiction remain. |
| certifiedTerminalData | Partial: two original-singleton fields supplied by terminalData_of_singleton_and_tip_bound; singleton existence and Y/H tip bound remain. |
| sixPairCases | Partial: structural length and odd-type obstructions; full case coverage and instantiation from actual side-degree/endpoint data remain. |
| sevenPairCases | Partial: shared full-side and singleton obstructions; full case coverage and instantiation remain. |

None of the six unconditional provider declarations is claimed complete. Other-role data are explicit parameters via ActualFiniteInstance, PreservingData, MixedInfiniteData, HalfTurnData and the relevant existing EF records.

## Dependencies and API

Reuse the common v5 Endpoint, Exterior, StripWords, RoundFive, FiniteGraph, LinearAlgebra and existing Zeta.Field lemmas, with no changes to shared definitions, fixed package pins or other role files. No legacy model/coverage checker is invoked. The role's import chain is EndpointCycles → Mixed → Terminal → SideBalance (each later module imports the previous one). Audit roots traverse types and proof bodies and reject forbidden legacy dependencies.

Remaining supply to derive: angleUnits identities outside HalfTurnData, global branch inventory, seven-pair tip/flat inventory, localization of preserving extremal pairing. The paper uses these as proved intermediate facts; they must not be introduced as unconditional new premises to the final theorem. If a common-interface extension is needed, propose it separately to the responsible role (actual side tangent transport and original/added branch incidence would be mathematically useful); no shared API edit is made.

## CI

Dedicated workflow: .github/workflows/dudeney-curved-v5-zeta.yml.
It checks pinned inputs and repository policy, builds SideBalance and its imports, then runs the role Audit.lean with 36 named proof roots, requiring standard Lean axioms only and the enumeration-free dependency-closure marker.
Initial runs [47744483831](https://github.com/tara-sooo/math/actions/runs/47744483831) and [47745414238](https://github.com/tara-sooo/math/actions/runs/47745414238): fixed dependencies and pin/policy checks passed, but EndpointCycles failed to compile. The latter job log (146397944850) reports a type mismatch at line 46 (double mate not simplified) and an induction hypothesis requiring an additional equality at line 59. Both diagnostics were addressed in `da6c39c8d3e2622fd2590cf812b8fa21deada7ae`: explicitly rewrite the double mate using `mate_involutive k`, and clear the original class equality before induction over ReflTransGen. Statements and assumptions are unchanged. Revalidation [47750896285](https://github.com/tara-sooo/math/actions/runs/47750896285) confirmed successful compilation of EndpointCycles (all its declarations), but Mixed.lean failed at line 142: the integral abelianization double was simplified to multiplication rather than addition. Repair `874b363fa56c14cdde771369bd405fb0b2f2fa9c` makes the product explicit and rewrites with `two_mul`. All other proof scripts and statements are unchanged. Revalidation [47751989990](https://github.com/tara-sooo/math/actions/runs/47751989990) confirmed successful compilation of EndpointCycles and Mixed. Terminal failed at lines 29, 101–102, 110 and 119: filtered singleton/pair cardinalities remained unsolved, equality-pattern substitution removed identifiers, and an unused simp argument was rejected. Repair `f193102a089c4a77427333a961222f9b790faf0d` explicitly identifies the filtered finite sets before computing cardinalities and uses named equalities rather than destructive substitution. Statements and assumptions unchanged; remote readback matched. Revalidation [47753396001](https://github.com/tara-sooo/math/actions/runs/47753396001) confirmed successful compilation of EndpointCycles, Mixed and Terminal. SideBalance failed at lines 23, 84, 91, 113, 129–130: finite weighted sums differed in decidability instances, scalar coercions left a numeral cast and nonlinear products, and unspaced `≤s` parsed as graph notation. Repair `12fb6328390b6ed8684794d5864409323baba4c9` uses pointwise sum congruence, numerical cast normalization and nonlinear arithmetic, and explicit comparison spacing. No theorem statement or assumptions changed. Remote readback matched. Revalidation [47755331312](https://github.com/tara-sooo/math/actions/runs/47755331312) confirmed that all previous SideBalance errors except scalar separation at line 96 were resolved. The remaining failure involved the coerced subfield numeral 2 in the polynomial identity. Repair `6eaca1e65ae1bb06abae3d06f39fb49e950e69ef` uses additive doubling instead of multiplication by a subfield numeral and `linear_combination hb` to prove the real identity; statement and assumptions unchanged. Remote readback matched. Revalidation [47756850067](https://github.com/tara-sooo/math/actions/runs/47756850067) reported no remaining proof errors; the only diagnostics were two unused `push_cast` tactics in SideBalance at lines 95 and 101, rejected by the linter. Repair `b624f64d22bca90c2146faa2745a7baa25eba2a3` removes exactly those two redundant tactics without changing any theorem or disabling any linter. Remote readback matched. Revalidation [47761076114](https://github.com/tara-sooo/math/actions/runs/47761076114) is running; full-role compilation and transitive audit not yet confirmed.
The common base's successful CI is not a verification of these new files.
