# Logarithmic length for polynomial prime-square paths in every degree

[Standalone Lean source](SigmaWingAll.lean) · [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) · [Two-adic slope lemma](GLIDE.md)

## Statement

Fix an integer D. Suppose n pairs of primes a_i and q_i, both at most N, satisfy a_i ≡ 1 mod 4 and q_i ≠ 2. Let A_i be rational polynomials with A_i(0) = a_i and L_i = q_i + b_i X with nonzero rational slopes b_i. Assume deg A_0 + 2 ≤ D and, throughout the interval,

    A_(i+1) L_(i+1)² + 1 = (A_i + 1)(L_i² + L_i + 1)

as polynomial identities. Then

    n ≤ rate(D) (floor(log₂ N) + 2).

**SigmaWing.logarithmic** gives this bound, with rate defined in the file. It is uniform in all coefficients and in the choice of the slopes. Both primes may be small. The two primes need not be distinct. The constants are intentionally generous. For degree four and five there are smaller constants in the specific arguments in [Oar](https://github.com/SeokhunEom/open-math-agents/blob/6fd453e5ea4e6acedd12d4017674eec15d4d50bc/research/Erdos409Sigma/OAR.md) and [Hinge](https://github.com/SeokhunEom/open-math-agents/blob/4e9cda43deba076e3f3fe1733a87cd84d1551aec/research/Erdos409Sigma/HINGE.md).

This theorem covers polynomial lifts with affine base primes. A recurrence at X = 0 alone gives no such identity. In particular, this does not settle termination or the fixed-length packing question.

## Proof

1. The slope theorem in the file shows that at most D − 2 indices have submaximal two-adic norm. On a long remaining interval rescale the input so all slopes have norm one. Dyadic reduction is now available. Write T = X+1 in the residue field. The initial form of the state A_i L_i² differs from T³ by a multiple of T² at each step. More precisely, a difference H T² is sent to H (T²+T+1). The second factor is a unit at zero in the T coordinate. Iteration gives divisibility by T raised to twice the length at the start, hence exact equality with T³ in the residue field for a sufficiently long run. The cofactor reduces to T.
2. Translate the center so the common reduction is X. In this coordinate write A_i = 2 B_i − X and L_i = X + 2 U_i. The coefficients of B_i and U_i are two-adically integral. The old input zero corresponds to the new input one. With primes denoting the next row, direct expansion gives

       B' X² = B(X²+X+1) + U(X+1) + 2 E
       E = (2B−X)U(X+U) + U(B+U) − (2B'−X)U'(X+U').

   The constant and linear terms recover the two coefficients of U from those of B up to twice an integral expression. Coefficient k+2 shows that the change in coefficient k of B is an integral combination of higher coefficients plus twice an integral expression in the current and next rows. This is triangular in every degree.
3. Set p = 2^(D+1). On every residue class modulo p, the j-th forward difference is divisible by 2^j in the dyadic integers, up to order d after reserving d extra terms on the right. The proof in **Chart.smooth** doubles a shorter stride once for each coefficient level. The half-difference over a doubled stride is the ordinary difference over the shorter stride plus a telescoping sum of half-differences of the increments. Higher coefficient levels are already controlled, and each error term has its factor of two. Multiplication and addition preserve regularity. The low coefficients recover U at the new order.
4. If all primes are below 2^d, take order 2d. The d-th difference at stride 2p is divisible by 4^d. Its ordinary absolute value is strictly smaller than 4^d, so it vanishes. Newton interpolation recovers polynomials on the 2p residue classes. Enough values give the prime-square identities between the classes and the translation identity at the end.
5. Such a translated cycle cannot exist. Degrees and absolute leading coefficients force both coordinates to have positive degree. Comparing the next coefficients bounds the degree of the state by two, while the state has degree at least three. The key linear-coordinate estimate also covers small primes. For a nonzero integral slope of magnitude k no larger than the period, one residue class modulo k+1 gives multiples of k+1. Taking two samples from this class forces two equal prime values, impossible for a linear polynomial.

The resulting bound is linear in d on each constant-norm interval. Splitting at the exceptional indices gives the asserted rate.

## Verification

The standalone file incorporates the previously checked slope argument and the parts of the interpolation and prime-cycle arguments used here. It imports only Mathlib.

[Verification script](check-wing.py) · [207 axiom reports](checks/SigmaWingAll.axioms.txt) · [Lean 4.33.1](checks/wing-4.33.1.log) · [Lean 4.34.1](checks/wing-4.34.1.log)

Use `python3 check-wing.py --lean /path/to/bin/lean --mathlib /path/to/built/mathlib`, with `--packages /path/to/packages` if needed. Each logged run compiles in a fresh directory, treats warnings as errors, matches the axiom reports, and independently replays the result with leanchecker.
