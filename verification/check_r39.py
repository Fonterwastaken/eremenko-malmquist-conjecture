"""Exact R39 regressions. These are not a proof of the conjecture."""
from math import comb
import sympy as sp

u, v = sp.symbols("u v")
cases = 0
for n in range(2, 9):
    for d in range(n - 1, n + 5):
        for slopes in (
            list(range(n)),
            [(-1)**i * (i + 1) for i in range(n)],
            [sp.Rational(i, i + 1) for i in range(n)],
        ):
            M = sp.Matrix([[comb(d, j) * a**j for a in slopes] for j in range(n)])
            assert M.det() != 0
            cases += 1
assert sp.expand(u + v + (-u-v)) == 0
assert sp.expand(u**3 + v**3 + (-u-v)**3 + 3*u*v*(u+v)) == 0
assert sp.expand(u**3 + v**3 + (-u-v)**3) != 0
print(f"Finite-jet Vandermonde: {cases} exact nonzero determinants")
print("Dependent triple: order-one cancellation and order-three separation PASS")
dims = 0
for e in range(2, 13):
    for k in range(1, 51):
        for n in range(1, 12):
            for g in range(0, 7):
                b = n * max(1, n-1)
                if k >= 2*(g+b) + 2:
                    assert k+1-g-(k//e+b) > 1
                    dims += 1
print(f"Trace-jet dimension: {dims} exact finite cases PASS")
