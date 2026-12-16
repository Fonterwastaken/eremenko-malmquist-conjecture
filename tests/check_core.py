"""Exact finite arithmetic and formal-series regression tests, not a proof of the conjecture."""
from math import comb, factorial
from fractions import Fraction
import sympy as sp

count = 0
for n in range(2, 13):
    for e in range(2, n+1):
        for g in range(0, 21):
            d = max(g+1, 2, factorial(n)*(2*e+2))
            k = d+g-1
            U = comb(d+n-1,n)
            C = e*k*d**(n-e)
            assert k >= 2*g-1
            assert k <= 2*d
            assert U >= Fraction(d**n, factorial(n))
            assert C <= 2*e*d**(n-1)
            assert U-C > 1
            count += 1
print(f'Dimension bound: {count} exact cases PASS')

# D = d/dz + t^(1-e)*(1+z*t+t^2)*d/dt.
# Solve D h = 1 to finite order by triangular recursion.
z,t = sp.symbols('z t')
for e in range(2,7):
    N = e+12
    h = {}
    for j in range(N-e+1):
        get = lambda k: h.get(k, sp.Integer(0))
        h[j+e] = sp.expand(((1 if j == 0 else 0)-sp.diff(get(j),z)
                  - z*(j+e-1)*get(j+e-1)-(j+e-2)*get(j+e-2))/(j+e))
    H = sum(v*t**k for k,v in h.items())
    residual = sp.Poly(sp.expand(sp.diff(H,z)+t**(1-e)*(1+z*t+t*t)*sp.diff(H,t)-1),t)
    assert all(residual.nth(j)==0 for j in range(N-e+1))
    assert h[e]==sp.Rational(1,e)
    print(f'Formal coordinate e={e}: coefficients 0..{N-e} PASS')

# Algebraic cancellation example e=n=2; x_i=1/W_i.
x,y=sp.symbols('x y')
assert sp.expand((x+y).subs(y,-x)) == 0
assert sp.expand((x*y*(x+y)).subs(y,-x)) == 0
print('Explicit two-branch cancellation PASS')

# cubic identity
A,c,d,q,x=sp.symbols('a c d q x')
assert sp.expand((A*x**3+3*A*q*x**2/2+c*x+d)*(2*x+q)+(-A*q**3/2+c*q-2*d)*x - (2*A*(x**2+q*x)**2+(2*c-A*q*q/2)*(x**2+q*x)+d*q)) == 0
print('Cubic identity PASS')