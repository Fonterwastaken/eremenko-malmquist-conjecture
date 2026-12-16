# R62 — finite-jet local cancellation without infinite-series specialization

16 December 2026. Classical lemma for the candidate proof; not yet formalized in Lean.

Let P be a polar place, t a uniformizer, Dt=t^(1-e)b with e>=2 and b regular and a unit. Fix a positive integer k bounding the pole order of the chosen cancellation function f, and choose N>=e+k-1 (for definiteness N=e+k). Over S, the triangular recursion for Dh=1 gives a polynomial h(t) of degree <=N, starting at t^e, with

Dh-1 in t^(N+1-e) O_P,   h_e = 1/(e b(0)).

Here h(t) has coefficients in S. Choose the root of h_e in S and solve the finite root recursion for a polynomial W(t) of degree <=N-e+1 such that W/t is a unit and W^e-h is in t^(N+1) O_P. These are finite algebraic identities with regular rational quotients at P. Choose f by the trace-kernel argument of R51, using this finite polynomial W as uniformizer and cancelling its negative coefficients at multiples of e. All conditions depend only on a finite jet of W. No infinite coefficient recursion or infinite series needs to specialize to the complex base.

Spread out the finite curve data and the rational functions b, (Dh-1)/t^(N+1-e), (W^e-h)/t^(N+1), W/t, and the regular remainder of the negative Laurent part of f. Invert finitely many small coefficients as in R45/R51. At each good coefficient germ over q=z-z0, all these data retain regularity and the specified units. Every local tuple specializing to P has t of positive Puiseux order alpha. From

d(t^e)/dq = e b(q,t),

and b a unit, we obtain e alpha-1=0, hence alpha=1/e. The leading coefficient of t satisfies a^e=e b(0,0). Distinct tuples through P with the same t must coincide by the etale local chart.

There cannot be two distinct t-series t1,t2 with the same leading coefficient a. If beta=ord_q(t1-t2)>1/e, then the factorization of the difference of e-th powers gives ord_q(t1^e-t2^e)=beta+(e-1)/e, since e a^(e-1) is nonzero. Differentiation subtracts one from this strictly positive order. But b(q,t1)-b(q,t2) has order at least beta, by regularity in the completed etale chart (difference divisible by t1-t2). The equation for d(t^e)/dq would give beta-1/e>=beta, impossible. Thus at most one tuple corresponds to each of the e possible leading coefficients. If any polar tuple exists, the local Puiseux automorphisms fixing the coefficient germ permute the tuples and act transitively on the e leading coefficients. Exactly one full cycle occurs.

For the finite polynomial h, the ordinary chain rule now suffices. Along any polar tuple,

ord_q(dh/dq-1) >= (N+1-e)/e,

and h has zero constant term. In characteristic zero differentiation of a nonzero Puiseux series of positive order subtracts one, so

ord_q(h-q) >= (N+1)/e.

Likewise W^e-h has order at least (N+1)/e. Hence W^e-q has that order. Write s=q^(1/e). For each polar tuple there is a unique e-th root of unity ζ^j matching the leading coefficient of W/s (the leading coefficient is an e-th root of unity because W^e-q has order >1). All other factors W-ζ^l s have order exactly 1/e. Thus

ord_q(W-ζ^j s) >= (N-e+2)/e.

The inequality includes equality W=ζ^j s by interpreting zero as infinite order. For 1<=l<=k, factoring the difference of inverse powers gives

ord_q(W^(-l)-(ζ^j s)^(-l))
  >= ord_q(W-ζ^j s)-(l+1)/e
  >= (N-e+1-l)/e >= 0.

Write f = sum_{l=1}^m a_{-l} W^(-l) + r, m<=k, with r regular at P. These finitely many coefficients and the regularity of r are included in the good specialization data. Consequently, modulo regular Puiseux series, the value of f on the j-th tuple equals sum a_{-l}(q)(ζ^j s)^(-l). Across the complete cycle the same coefficients a_{-l}(q) occur. The sum of the root-of-unity factors is zero unless e divides l, in which case the corresponding coefficient is zero by construction. The finite sum is regular, so the trace has no pole above the good base value.

This proves exactly the local cancellation used in the global proof, with finite polynomial h,W and finitely many rational regularity conditions. It removes the need to specialize all infinitely many coefficients of h or W, and the chain rule for infinite series. The completed etale chart, finite spreading out, Puiseux differentiation and the extension of embeddings remain proof obligations for Lean. No new claim of a fully checked solution is made.
