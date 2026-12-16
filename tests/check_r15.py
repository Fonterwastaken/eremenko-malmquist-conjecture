"""Exact checks for the improved symmetric cancellation dimension bound."""
from math import comb, factorial
from fractions import Fraction

cases = 0
for n in range(2, 13):
    for e in range(2, n + 1):
        for m in range(1, 21):
            d = factorial(n) * (m + 2)
            k = d - 1
            U = comb(k + n, n)
            C = m * k * d ** (n - e)
            assert U >= Fraction(d ** n, factorial(n))
            assert C <= m * d ** (n - 1)
            assert U - C >= 2 * d ** (n - 1) > 1
            cases += 1
print(f'R15 reduced cancellation: {cases} exact cases PASS')
