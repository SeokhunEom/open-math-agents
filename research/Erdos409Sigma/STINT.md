# Finite tests on residue paths

The two files give three finite inequalities for the bounded-cofactor approach to Erdős 409. They concern the same question. How can an affine path keep avoiding a residue at many primes?

## Translations along contracting ratios

Take a prime p, B ≥ 2, d ≥ 1 and a path in Fₚ of length n = 3(B−1)⌊log₂ p⌋, starting at T₀ = 1. Each step satisfies aᵢ Tᵢ₊₁ = bᵢ Tᵢ with integers 0 < bᵢ < aᵢ ≤ B. For any probabilities μ and ν on Fₚ assume that μ gives mass at most 1/2 to every set of cardinality at most p^(1/d). For every R ⊆ Fₚ the [mean translation bound](SigmaGneissAll.lean#L840) is

    E_{z∼μ} avg_{i=0,…,n} ‖ν(· + Tᵢ z) − ν‖₁
      ≥ rate(B,d) ( |R|/p − 2ν(R) ) / 3.

The constant is explicit and positive. The [exception count](SigmaGneissAll.lean#L538) codes a residue by its initial representative and the exceptional steps in the recursion on centered representatives. The Fourier estimate applies this count to the square root of ν. In this test, one law μ provides the translations along the whole path.

## Counts for affine walks

* [Weighted coverage](SigmaObsidianBoxes.lean#L1035) uses a finite stationarity identity for stalls and a mixture of windows with fixed past and small atoms. It lower bounds the sum of (log p)/p times the probability of having more than ηp distinct roots by the end of the prescribed window for p. The error comes from a [collision estimate](SigmaObsidianBoxes.lean#L251), the time allowance and the uncovered mass.
* [Two-sided resampling](SigmaObsidianBoxes.lean#L2130) considers an injective integer bias code and a common affine action at a set of primes. Require an atom bound on the good event conditional on either endpoint together with its phase. If each coordinate set misses at least an η proportion of its field and the displayed scale and code inequalities hold, the probability of a good event on which the final translated sets all contain zero is at most 2c. The [scale conditions](SigmaObsidianBoxes.lean#L1326) are part of this statement.

The hypotheses on the common translation law, or on conditional atoms at both endpoints of a suitable box, remain to be obtained for the intended trajectory. No entropy dichotomy or termination theorem follows here.

## Verification

Run `python3 check-stint.py --lean LEAN_BINARY --mathlib BUILT_MATHLIB`, with `--packages PACKAGE_DIRECTORY` if needed. Both files import only Mathlib. The checker compares the source hashes and 65 + 133 axiom reports before independent kernel replay. Logs record the precise pins for [Lean 4.33.1](checks/stint-4.33.1.log) and [Lean 4.34.1](checks/stint-4.34.1.log).
