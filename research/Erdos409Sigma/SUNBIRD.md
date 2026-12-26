# A common prime in consecutive divisor-sum iterates

Let x and y be positive integers with y + 1 = σ(x). If q is prime, qᵏ divides x and qᵐ divides y, then

> qᵏ qᵐ ≤ q y.

The exponents need not be maximal. This is [SigmaJade.primary](SigmaSharedPrime.lean#L176). For instance, with x = 8 and y = 14, the common prime 2 gives 16 ≤ 28. The result bounds accumulation at one prime in a pair of terms. The termination problem remains open.

## Proof

Take k to be the full exponent at x and write G = 1 + q + … + qᵏ. By multiplicativity y + 1 = Gs. The [residue bound](SigmaSharedPrime.lean#L103) holds for any integer q ≥ 2 with qᵐ dividing y. Choose the least multiple e of k + 1 at least m. The number y + qᵉ is divisible by both qᵐ and G, since G divides qᵉ − 1. These factors are coprime, so Gqᵐ ≤ y + qᵉ. Since e ≤ m + k, this gives

> qᵐ (1 + q + … + qᵏ⁻¹) ≤ y.

For k ≥ 1 the term qᵏ⁻¹ suffices. For k = 0 use qᵐ ≤ y. A [complementary bound](SigmaSharedPrime.lean#L55) gives qᵐ < (q + 1)s for k ≥ 1, improving to [qᵐ ≤ s + q − 1](SigmaSharedPrime.lean#L153) when m ≤ k + 1.

## Verification

Run `python3 check-sunbird.py --lean LEAN_BINARY --mathlib BUILT_MATHLIB`, adding `--packages PACKAGE_DIRECTORY` for an external Lake packages directory. The same Mathlib-only file passed strict builds, ten axiom checks and independent kernel replays with [Lean 4.33.1](checks/sunbird-4.33.1.log) and [Lean 4.34.1](checks/sunbird-4.34.1.log).
