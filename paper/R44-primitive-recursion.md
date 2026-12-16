# R44 — triangular primitive and regular coefficient rings

Let e>=2 and Dt=t^(1-e)b(t), b(t)=sum b_j t^j with b_0 nonzero. Put h=t^e g(t), g=sum c_n t^n. The equation Dh=1 is equivalent to

t^e D_coeff(g) + b(t)(e g+t g') = 1.

Its n-th coefficient is

(n+e)b_0 c_n + sum_{0<=j<n} b_{n-j}(j+e)c_j + [n>=e]D(c_{n-e}) = [n=0].

This recursively determines the full sequence c_n over the coefficient field. In a subring R preserved by D, if every b_j belongs to R and b_0 and all positive integers are units there, then every c_n belongs to R, by strong induction on n. In the good local chart R=C[[q]], these hypotheses hold. In particular no new exceptional points are created by the infinitely many primitive coefficients. The leading coefficient is c_0=(e b_0)^(-1). A chosen e-th root of this unit determines the root W of h by a second triangular recurrence, with unit leading term and divisions only by positive integers and powers of that unit.

The Lean core now contains primitiveCoeff, primitiveCoeff_equation and primitiveCoeff_mem_subring. They concern the actual recursion and its regularity; identification with the full polar derivation, formal roots and specialization of the curve are separate tasks. R42 also constructs the cyclic rotations of a genuine Laurent series and states that their sum has nonnegative order under the cancellation conditions.

## Exact local regression, run 16 December 2026

The following Python/SymPy check was executed in the working environment. It independently constructs the recurrence and checks each coefficient of the convolution expression, including the derivative term, and absence of poles at q=0. It tests a constant and a nonconstant unit b_0 for e=2,...,6.

```python
import sympy as s
q=s.symbols('q')
checks=0
for e in range(2,7):
    for b0 in (s.Integer(2),1+q):
        N=12 if b0==2 else 6
        b=[b0]+[s.Integer(j%3-1)+q**(1+j%2) for j in range(1,N+1)]
        g=[]
        for n in range(N+1):
            low=sum(b[n-j]*(j+e)*g[j] for j in range(n))
            prev=s.diff(g[n-e],q) if n>=e else 0
            g.append(s.cancel(((1 if n==0 else 0)-low-prev)/((n+e)*b0)))
        for n in range(N+1):
            actual=sum(b[i]*(n-i+e)*g[n-i] for i in range(n+1))
            actual+=s.diff(g[n-e],q) if n>=e else 0
            assert s.cancel(actual-(1 if n==0 else 0))==0
            assert s.denom(s.cancel(g[n])).subs(q,0)!=0
            checks+=1
print(f'R44: {checks} exact coefficient identities and regularity checks PASS')
```

Actual output: R44: 100 exact coefficient identities and regularity checks PASS.

Finite regression is not proof of the infinite recursion. The mathematical induction above and the Lean statements are distinct from the test. The latest Lean build must be checked before claiming the new statements are kernel-verified.
