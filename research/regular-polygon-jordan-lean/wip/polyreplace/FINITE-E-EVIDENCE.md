# Finite genuine seed component orbits → actual weak E
Date 2026-12-26 (UTC); strict Lean 4.32.2, `-E hasSorry -DwarningAsError=true`.
`ProbeFull` expands the original local source bodies in dependency order
and imports the actual objects for ActualSaturation, PolyContactLift,
PolygonalVolume, and the third-party weak polygon predicate, Chunk005.
No declaration body of the endpoint is replaced by an assumption. A
diagnostic is not an importable canonical packaging of the individual files.
No assertion here that all seed components are always finite.

```
START ProbeFull 2026-12-26T06:25:55Z
EXIT 0 2026-12-26T06:26:26Z
elapsed=31.229 user=24.908 sys=6.487
'CurvedJ3.PolyReplace.redraw_union_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvedJ3.PolyReplace.FiniteSeams.guarded_redraw' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvedJ3.PolyReplace.GuardedEdges.verify_host' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvedJ3.PolyReplace.FiniteSeams.polygonalize_live' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvedJ3.PolyReplace.ResidualCut.whole_matches' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvedJ3.PolyReplace.polygonalize_actual_finite_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvedJ3.PolyReplace.finite_residual_implies_E_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvedJ3.PolyReplace.physical_puncture_of_intrinsic' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvedJ3.PolyReplace.MaterialCuts.terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RegularJordan.OutsideContact.actual_finite_residual_to_E' depends on axioms: [propext, Classical.choice, Quot.sound]
'RegularJordan.OutsideContact.actual_slot_saturation_to_E' depends on axioms: [propext, Classical.choice, Quot.sound]
'RegularJordan.OutsideContact.actual_upper_bound_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'RegularJordan.OutsideContact.actual_component_orbits_to_E' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## Exact source fingerprints
module	source SHA-256
---	---
PolySoftMatch	9878dc1eb4ce8b22e267d680e8d52bcc469d9f84c26a61fd62cd104e96e0d0ee
PolyGuardedEdges	1475860e81e1b9055832a17f98307928122597830e230ed935eee1f08786062d
PolyFromSeams	95289de39075933a485de227767f77883ce110e9499b0601831e7008977c32af
PolyResidualPolygon	e6df5f22dde0b8b8ed7f3ea082f1aa12da91ef03776ab197a281d0c171b3e530
PolyResidualCut	97c9e650ea398bb1d4593fb4ce50eda0238b9d9d4ea2e54a9b12d31e5d25923d
PolyTrueResidual	5ddefbfb0a4415a3426338e2865a735365b851c3a0ab04314f86b968ad4d4dfb
PolyFiniteEInput	ea9a37733c2513bc4ae59118f544f5e0dad0bb7d5090ebd2dfc023a468b819e2
PolyIntrinsicCut	0bbba121dd179e80438bd465247aa428f18063415e78f30847cfb7877066f0f0
PolyMaterialResidual	f8f09fa91fca069335fde8bfca9a98e9d4720e5ccc1bd58012901b838b719724
PolyActualFiniteResidual	c36c40738e813a3fee989e5ce51e2aec1f0592dc36673e8fab65cac772d6d91e
PolyWeakPort	ab080f1004c6a7ff68552abf51130bbf8e2bf8a7de6872be03a53b69754875a2
