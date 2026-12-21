# Recovering polynomial paths from integer prime pairs

[Lean proof](SigmaSnipeAll.lean) · [Polynomial length theorem](WING.md) · [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2)

Suppose a_i and q_i are primes and

    a_(i+1) q_(i+1)² + 1 = (a_i + 1)(q_i² + q_i + 1).

Call an edge small at level R if d q_(i+1) = u q_i + v for some integers u, d, v with ud ≠ 0 and all three absolute values at most R. The coefficients may change completely at each edge.

## An early edge with no small relation

**SigmaSnipe.quintic** assumes R ≥ 8, R^896 ≤ N, q_i > N, a_i q_i² ≤ N⁵ and a_i ≡ 1 mod 4. In a sufficiently long chain one of the first O(log N) edges has no small relation at level R. The result allows a_i = q_i, small cofactor primes and arbitrary residues of the bases modulo 3. The function **span 2 N** in the source gives an explicit bound on the number of edges to inspect. For example, at that edge the difference of the two bases has absolute value greater than R.

**SigmaSnipe.escape** generalizes the assertion to arbitrary polynomial size bounds. For each h ≥ 1, take q_i > N, a_i and q_i at most N^(2h−1), a_i ≡ 1 mod 4, R ≥ max(8, 2h+2), and R^cost(h) ≤ N. One of the first **span h N** edges has no such relation. The functions cost and span are explicit, and span is linear in the bit length for fixed h.

## Recovering the identities

The main new ingredient, **SigmaSnipe.recover**, concerns the integer recurrence alone. Only q_i needs to be prime for recovery. Assume q_i > R^cost(h), a_i ≤ q_i^(2h−1) and every edge is small. Once at least h transitions are present, the whole chain comes from rational polynomials with affine base coordinates and cofactor degree at most 2h−1.

* In a window of h transitions, assign 2h coefficients to each of h+1 polynomials and add a common denominator. There are h(2h+2)+1 unknowns. Each identity is linear in these unknowns and has degree at most 2h+1. On each affine line sample 2h+2 integer points of small height, using the residue class of the actual pair. Pigeonholing on these h(2h+2) tests gives a nonzero integral solution with small coefficients.
* To control coprimality, compose short relations. For any two nearby bases q and r one obtains dr = uq+v with small coefficients. If r divides q²+q+1 it divides the positive integer v²−uv+u², which is too small.
* Subtract the actual recurrence times the candidate denominator from the polynomial identities evaluated at the actual primes. The initial error is divisible by the product of all h subsequent squares, even when primes repeat. Short links keep the bases comparable. The degree and height bounds make the error strictly smaller than the modulus. All errors therefore vanish.
* Large integer inputs also prove the denominator nonzero and make every normalized cofactor polynomial unique. The charts agree on overlapping windows, and composing the affine changes gives a single polynomial parameter. [The dyadic argument](WING.md) now bounds the length.

The existence of an edge with no small relation does not exclude arbitrary prime-pair chains. In particular this result does not give a fixed-length hitting set or prove termination.

## Verification

[Verification script](check-snipe.py) · [68 new reports for 4.33.1](checks/SigmaSnipeAll.axioms.txt) · [68 new reports for 4.34.1](checks/SigmaSnipeAll.4.34.1.axioms.txt) · [Lean 4.33.1](checks/snipe-4.33.1.log) · [Lean 4.34.1](checks/snipe-4.34.1.log)

Use `python3 check-snipe.py --lean /path/to/bin/lean --mathlib /path/to/built/mathlib`. Add `--packages /path/to/packages` if needed. The checker builds [SigmaWingAll](SigmaWingAll.lean) and [SigmaSnipeAll](SigmaSnipeAll.lean) from source in a fresh directory, checks all 275 axiom reports against the expected outputs for each version, and independently replays both modules. One report differs. The 4.34.1 proof of `row_small` no longer uses `Classical.choice`. Both versions use only standard axioms. The only library dependency is Mathlib.
