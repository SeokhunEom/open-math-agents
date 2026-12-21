# A degree bound for submaximal two-adic slopes

[Lean source](SigmaGlideAll.lean) · [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2)

Consider a nonempty finite chain of polynomial identities over the rationals. At step i write

    P_i = A_i L_i²,     P_(i+1) + 1 = (A_i + 1)(L_i² + L_i + 1),
    L_i = q_i + b_i X.

The assumptions are b_i ≠ 0, |q_i|₂ = |A_i(0)|₂ = 1 and |A_i(0)+1|₂ = 1/2. For example, they hold for odd primes q_i and primes A_i(0) congruent to 1 modulo 4. Put D = deg P_0. No coefficient height bound or primality is required.

**SigmaGlide.Run.slopes** proves that at most D − 2 of the slopes have two-adic absolute value strictly smaller than the maximum. Repetitions count individually. In fact, on either side of the last maximum the bound is floor((D − 2)/2). The theorem holds in every degree.

**SigmaGlide.Run.normalized** says more. Take a nonzero t with |b_i t|₂ ≤ 1 for every i. If more than D/2 slopes give equality then the coefficients of P_0(tX) are all two-adically integral and at least one has norm one.

## Proof

For a rational polynomial P, consider the maximum of |P_j t^j|₂ over all coefficients. The initial form is obtained by substituting tX, dividing by a scalar of this maximum norm, then reducing modulo 2. It is independent of the choice of scalar. Its nonzero coefficients record exactly the indices attaining the maximum. The initial form of a product is the product of the initial forms.

Fix a submaximal slope b and take t = 1/b. Write B = max |b_i t|₂ ≥ 2. The initial forms of L_i and of its cyclotomic factor, in order of increasing |b_i t|₂, are

| Scaled slope | L_i | L_i² + L_i + 1 |
| --- | --- | --- |
| below 1 | 1 | 1 |
| 1 | X + 1 | X² + X + 1 |
| above 1 | X | X² |

When A_i has norm greater than one, the additions of one in the path do not affect the initial forms. On any such stretch each occurrence of the middle row consumes two copies of X + 1 from the starting form. The cyclotomic factor never supplies a copy.

Let l be the last maximum. At l, the norm of P_l is at least B², its initial form is divisible by X², and at equality its coefficient at degree two is nonzero. These three properties propagate backwards. Indeed, if the norm of A_i + 1 is at most one, equality is forced and the scaled slope must be maximal. The initial form of A_i + 1 has zero constant coefficient, making the next form divisible by X³, a contradiction. This proves the required strict inequality at every earlier step.

Just after l the norm is at least B²/2, by the constant term of A_l + 1. All remaining line norms are at most B/2 by discreteness. Strict dominance therefore propagates forwards to the end. Again the starting form is divisible by X².

On either side, each distinct scale charges twice its number of occurrences to the width of the initial form of a single fixed polynomial. Width is the difference between the largest and smallest nonzero indices. As the radius increases these intervals have disjoint interiors, since their indices maximize weighted coefficient norms. They all lie in [2,D]. Summing proves the two bounds.

This controls one obstruction in polynomial models of prime-square segments. It leaves the length of a run of maximal slopes open, and does not imply that all orbits in R2.H2 have such models.

## Verification

[Reproduction script](check-glide.py) · [81 axiom reports](checks/SigmaGlideAll.axioms.txt) · [4.33.1](checks/glide-4.33.1.log) · [4.34.1](checks/glide-4.34.1.log)

Run `python3 check-glide.py --lean /path/to/bin/lean --mathlib /path/to/built/mathlib`, adding `--packages /path/to/packages` if the dependencies are separate. The logs identify both Mathlib commits. Each run compiles the source with warnings as errors in a fresh build directory, compares the axiom reports and replays the resulting module with leanchecker.
