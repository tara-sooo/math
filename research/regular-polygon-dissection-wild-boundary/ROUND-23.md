# Native-agent Round 23 — simultaneous selection obstructions in the lifted rotation model

**Research checkpoint, not a resolution of the general problem.**

- [Locally constant selectors](round-23/locally_constant_rotation_selectors.md). A core assignment at a clean fixed transverse phase is locally constant on some open arc. Return blocks to that arc show that a finite piecewise equivariant selector must then exist, even for nondeterministic relations. This is strictly stronger than pointwise viable paths on each orbit.
- In the bijective viable-state subcase, every jump of a selector lies between two cut points in the same irrational orbit. Their algebraic relations give a finite exact candidate list and a finite compatibility graph. [Executed Q(\(\sqrt2\)) regression](round-23/permutation_selector.py) distinguishes rooted feasibility, nonselector permutation systems, nonconstant finite selectors, and fixed states. For appropriate fixed algebraic geometry, a negative test at a coefficient-field-independent height holds in a co-countable open transverse band, so cannot be dismissed as an unknown frontier's single exceptional slice.
- [Permutation quotients](round-23/permutation_quotients_of_lift_relations.md). Finite merges of nondeterministic states and transitions produce a bijective factor where available. An obstruction in the quotient rules out a selector of the actual states, even though the full relation can be nondeterministic and every rooted orbit matchable.

The exact algorithmic criteria have not been run over all remaining proper-nondiscrete hexagon–square data, and nondeterministic selector failure is not solved in general. No distinct-host counterexample is established.
