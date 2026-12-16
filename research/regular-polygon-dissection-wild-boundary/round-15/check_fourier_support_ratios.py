#!/usr/bin/env python3
"""Exact symbolic checks for the sample cases in fourier_support_sum.md."""
import sympy as s

for q, m, n, d, formula in [
    (8, 4, 8, 2, 2 * (s.sqrt(2) - 1)),
    (10, 5, 10, 5, 2 / s.sqrt(5)),
    (12, 3, 4, 3, 4 / (3 * s.sqrt(3))),
    (12, 4, 6, 3, s.sqrt(3) / 2),
    (12, 3, 12, 3, 4 * (2 - s.sqrt(3)) / s.sqrt(3)),
    (12, 6, 12, 3, 2 * s.sqrt(3) * (2 - s.sqrt(3))),
]:
    out = s.radsimp(s.simplify(n * s.tan(s.pi / n) / (m * s.tan(s.pi / m))))
    assert s.simplify(out - formula) == 0, (q, m, n, out, formula)
    algebraic = s.to_number_field(out, s.sqrt(d))
    conjugate = s.simplify(algebraic.as_expr().subs(s.sqrt(d), -s.sqrt(d)))
    assert conjugate.is_negative is True, (q, m, n, conjugate)
    print(f"C{q} {m}/{n}: {out}; conjugate {conjugate} < 0")

for m, n in [(3, 6), (4, 12)]:
    out = s.radsimp(s.simplify(n * s.tan(s.pi / n) / (m * s.tan(s.pi / m))))
    ratio = s.simplify(out / 2)
    a = s.sqrt(3) / 3 if m == 3 else s.sqrt(3) * (s.sqrt(3) - 1) / 2
    assert s.simplify(ratio - a * a) == 0, (m, n, out, ratio, a)
    print(f"exception {m}/{n}: {out} = 2*({s.simplify(a)})^2 over Q(sqrt(3))")
