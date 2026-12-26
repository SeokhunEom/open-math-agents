# Local orders and timed residue transitions for quartic contacts

This is a partial result for the sigma iteration in Erdős 409. The input is a sequence of quartic contacts in a field with a multiplicative valuation, a chosen base strictly between zero and one, and reduction to a characteristic-zero field. The exact hypotheses include a short list of allowable orders, integrality, sample and derivative conditions. The passage from long paths of rational points to these hypotheses and the global height estimates remain separate tasks.

## What the local calculation gives

Use the [row coordinates](SigmaQuarticLocal.lean#L344) with leading coefficient b, contact w, change of scale m, D = w² + w + 1, Z = 2w + 1, U = bD² and X = 1/U. An order j means the valuation equals base to the power j. [Ready.classify](SigmaQuarticLocal.lean#L663) gives this table.

| State | b | D | m | U |
| --- | ---: | ---: | ---: | ---: |
| N | −4 | 2 | 0 | 0 |
| R | −4 | 2 | −2 | 0 |
| F | −4 | 0 | −2 | −4 |
| L | 4 | 0 | 0 | 4 |
| S | 4 | −4 | 2 | −4 |
| V | 4 | −2 | 1 | 0 |
| T | 0 | 0 | 0 | 0 |

For example a transition S to F constrains the reduced ratio r = l²/(bk) and the next Z by [a polynomial equation](SigmaQuarticLocal.lean#L1157), even without dividing by a possibly vanishing denominator. [Cell.edge](SigmaQuarticLocal.lean#L1474) packages this with the other transitions. At low states we use the preceding row to justify a unit constant term. This accounts for the offset by one in the observation sequence.

* [Trace.alg](SigmaQuarticLocal.lean#L2020) proves algebraicity of the reduced X at N and R when the trace reaches T at the cut.
* [Trace.late](SigmaQuarticLocal.lean#L2069) uses two separated bounds on the windows of [Parula](PARULA.md). Beyond the second window, up to an inactive cut, U has nonnegative order.
* [Trace.estimate](SigmaQuarticLocal.lean#L2313) selects two [charts](SigmaQuarticLocal.lean#L2182) for consecutive rows. Four times the sum of their allowed gains, less the two orders of U, covers the negative part of the second order of U up to five times the absolute order of b at the cut. The predicate Paid records three distinct valuation conditions, including strict reduction to zero. The finite-place fee and summation still need justification for rational samples.
* [Kind.balance](SigmaQuarticLocal.lean#L2100) and [Trace.forced](SigmaQuarticLocal.lean#L2327) control the remaining transition R to V using a positive order of U − 1.

## Verification

Run `python3 check-grebe.py --lean LEAN_BINARY --mathlib BUILT_MATHLIB` with a matching toolchain and Mathlib checkout. Supply `--packages PACKAGE_DIRECTORY` for a separate Lake package directory. The script checks both source digests, rebuilds both modules in a fresh directory, compares 122 and 216 axiom reports, and runs leanchecker on each. The checked runs are recorded for [4.33.1](checks/grebe-4.33.1.log) and [4.34.1](checks/grebe-4.34.1.log).
