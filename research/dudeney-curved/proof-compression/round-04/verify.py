"""Exact algebra checks for R4; not a theorem verifier.
Requires Python 3 and SymPy. Run: python3 verify.py
"""
import sympy as s

L, M, x, t = s.symbols('L M x t', real=True)
h = s.sqrt(3)
u, v = s.symbols('u v')
sol = s.solve([x - (t + h*v)/2, u - (h*t - v)/2], [u, v])
print('meeting:', sol)
assert s.simplify(sol[u] - (2*t-x)/h) == 0
assert s.simplify(sol[v] - (2*x-t)/h) == 0

umin = s.simplify(sol[u].subs({t:M/h, x:2-L/h}))
umax = s.simplify(sol[u].subs({t:2-M/h, x:L/h}))
vmin = s.simplify(sol[v].subs({x:L/h, t:2-M/h}))
vmax = s.simplify(sol[v].subs({x:2-L/h, t:M/h}))
print('bounds:', umin, umax, vmin, vmax)
assert s.simplify(umin - (L+2*M-2*h)/3) == 0
assert s.simplify(L - umax - 2*(2*L+M-2*h)/3) == 0
assert s.simplify(vmin - (2*L+M-2*h)/3) == 0
assert s.simplify(M - vmax - 2*(L+2*M-2*h)/3) == 0

c, d = s.symbols('c d', real=True)
A, B = (1-c)/d, (1-d)/c
assert s.factor((A+B+A*B-1)*c*d) == -(c*c+d*d-1)
print('same-side width numerator:', s.factor((A+B+A*B-1)*c*d))

# For a balanced component, all possible numbers of present T and S tips.
pairs = [(m,n) for m in range(4) for n in range(5) if (2*m-3*n)%6 == 0]
assert pairs == [(0,0),(0,2),(0,4),(3,0),(3,2),(3,4)]
print('allowed corner counts:', pairs)

# 3*a > 2*h, a^4=3, h^2=3, by positive fourth powers.
assert 3**5 > 2**4*3**2
print('strict crossing for equal full sides: 243 > 144')
