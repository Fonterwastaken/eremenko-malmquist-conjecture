"""Finite constructive cancellation checks (not a proof of the conjecture)."""
from collections import defaultdict
from itertools import combinations_with_replacement, permutations
from math import comb
import sympy as sp


def mul(a, b, e):
    out = defaultdict(int)
    for (p, z), x in a.items():
        for (q, w), y in b.items():
            out[p + q, (z + w) % e] += x * y
    return {k: v for k, v in out.items() if v}


def case(n, e, k, f):
    # z represents a primitive e-th root of unity; t is the cycle parameter.
    z = sp.Symbol('z')
    cyclo = sp.Poly(sp.cyclotomic_poly(e, z), z)
    basis = list(combinations_with_replacement(range(k + 1), n))
    assert len(basis) == comb(k + n, n)
    m = -min(f)
    assert m > 0
    powers = []
    for j in range(e):
        a = {(p, j * p % e): v for p, v in f.items()}
        pows = [{(0, 0): 1}]
        for _ in range(k):
            pows.append(mul(pows[-1], a, e))
        powers.append(pows)
    columns = []
    for exps in basis:
        raw = defaultdict(int)
        for perm in set(permutations(exps)):
            a = {(0, 0): 1}
            for j in range(e):
                a = mul(a, powers[j][perm[j]], e)
            for (p, w), v in a.items():
                if p < 0:
                    raw[p, perm[e:], w] += v
        col = {}
        for p, rest in sorted({(p, rest) for p, rest, w in raw}):
            r = sp.Poly(sum(raw[p, rest, w] * z**w for w in range(e)), z).rem(cyclo)
            if not r.is_zero:
                assert p % e == 0, (n, e, p)
                for (j,), v in r.terms():
                    col[p, rest, j] = v
        columns.append(col)
    rows = sorted(set().union(*(set(c) for c in columns)))
    A = sp.Matrix([[col.get(r, 0) for col in columns] for r in rows]) if rows else sp.zeros(0, len(basis))
    ker = A.nullspace()
    assert len(ker) > 1, (n, e, k, len(ker))
    vec = next(v for v in ker if any(v[j] for j in range(1, len(basis))))
    assert A * vec == sp.zeros(len(rows), 1)
    # Verify the selected cancellation polynomial directly using exact algebra.
    t = sp.Symbol('t')
    xs = sp.symbols(f'x0:{n-e}')
    subs = [sum(v * z**(j*p % e) * t**p for p, v in f.items()) for j in range(e)] + list(xs)
    expr = sum(vec[i] * sum(sp.prod(subs[j]**a for j, a in enumerate(perm))
                           for perm in set(permutations(exps)))
               for i, exps in enumerate(basis) if vec[i])
    poly = sp.Poly(sp.expand(expr * t**(e*m*k)), t)
    for p in range(e*m*k):
        coeff = sp.Poly(poly.nth(p), z).rem(cyclo)
        assert coeff.is_zero, (n, e, k, p)
    print(f'n={n}, e={e}, m={m}, k={k}: {len(basis)} unknowns, '
          f'{len(rows)} exact rows, nullity={len(ker)}; direct cancellation PASS')


if __name__ == '__main__':
    case(2, 2, 3, {-1: 1, 0: 2, 1: 3})
    case(3, 2, 4, {-1: 1, 0: 2, 1: -1})
    case(3, 3, 3, {-1: 1, 0: 2, 1: 3})
    case(4, 2, 4, {-1: 1, 0: -2, 1: 1})
    case(3, 2, 6, {-2: 1, -1: 1, 0: 2, 1: 1})
