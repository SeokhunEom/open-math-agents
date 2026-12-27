# A lower bound for the number of nonzero polynomial roots

Let P and A be real polynomials. Assume that c and a are positive, n is a positive integer, and

- c Xⁿ − 1 divides P + 1, and P(a) > 0.
- A(0) is nonzero, P divides A X P′, and P divides a power of A X.

Then **n < 2 deg A**. In particular, one can use the squarefree part of P with its possible factor X removed. See [bound_real](SigmaCircleDegree.lean#L546) for the divisibility formulation and [bound_rat](SigmaCircleDegree.lean#L605) for its rational specialization.

## Why the inequality is strict

Choose r > 0 with c rⁿ = 1. The function t ↦ |P(r exp(it))|² is one at each of the n equally spaced angles, and at the endpoint 2π. [Rolle's theorem](SigmaCircleDegree.lean#L122) supplies n distinct critical points in the open arcs between consecutive angles.

Write P B = A X P′. The [critical point relation](SigmaCircleDegree.lean#L239) says that A times the complex conjugate of B equals B times the complex conjugate of A. This also holds at the positive real point r, giving an extra zero. At a root of P on the circle, the power divisibility ensures that A vanishes there.

On the circle one may replace the conjugate of z by r²/z. Reversing the two polynomials and clearing powers of z gives a polynomial of [degree at most twice deg A](SigmaCircleDegree.lean#L415). It is [nonzero](SigmaCircleDegree.lean#L424) because the highest and lowest exponents present in P differ. Indeed P(r) = −1 and P(a) > 0 exclude a single monomial. Counting the n + 1 distinct zeros gives the result.

This lemma treats one prime-power coordinate in a partial estimate for the divisor-sum iteration. Termination remains open.

## Verification

Run `python3 check-harrier.py --lean LEAN_BINARY --mathlib BUILT_MATHLIB`, adding `--packages PACKAGE_DIRECTORY` for a separate Lake packages directory. The same Mathlib-only source passed strict builds, 50 axiom checks and independent kernel replays with [Lean 4.33.1](checks/harrier-4.33.1.log) and [Lean 4.34.1](checks/harrier-4.34.1.log).
