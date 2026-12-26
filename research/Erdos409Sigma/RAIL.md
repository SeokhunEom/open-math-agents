# The prime estimates for genuine quartic paths

This connects the [arithmetic of quartic paths](ANHINGA.md) with the [uniform finite selection](AVOCET.md). Both parts now apply to the same rows of a sequence of longer and longer split paths.

A [sample](SigmaQuarticSourceAll.lean#L974) consists of a path, positive G and M with L = G⁴ M and a split at the last point. Read row i from point i+1. This shift supplies an incoming edge for the obstruction [U ≠ 1](SigmaQuarticSourceAll.lean#L72), proved using the contact equation modulo 3 and the prime sample residues.

## The prime input

At a prime p take x = ord G − ord C and let y be its value at the next point. Then ord b = 4x + ord M and ord m = x − y. Use the error

    E = 4 (ord M + ord 2 + 2 ord 3).

[The movement bound](SigmaQuarticSourceAll.lean#L845) says either |y−x| ≤ E, |y+x| ≤ E, or |y| ≤ E and −x ≤ E. In the last option the current negative side cannot jump directly to zero when its order is large compared with the error. [The derivative guard](SigmaQuarticSourceAll.lean#L925) follows from the backward integral guard after translating to the prime coordinate.

For a nonzero level the prime is smaller than every prime sample. In fact it divides the present C or divides G, which in turn divides the terminal C. This proves the unit condition needed for the next sample. The [complete input](SigmaQuarticSourceAll.lean#L962) holds at each step.

## Consequence

For every sequence of primes and comparison scale used by Avocet, E is negligible. Choose the amplitude from the absolute initial level if non-negligible, or use the comparison scale otherwise. [The motion argument](SigmaQuarticSourceAll.lean#L186) works at all fixed times with this same amplitude. It gives [the required local traces](SigmaQuarticSourceAll.lean#L528).

For an unbounded ultrafilter along which the path lengths tend to infinity, [first_bound and second_bound](SigmaQuarticSourceAll.lean#L1036) now give the first two estimates at ordinary primes. [The remaining alternatives](SigmaQuarticSourceAll.lean#L1048) require the time bound from [Linnet](LINNET.md), kept as an explicit hypothesis in this Mathlib-only package. Summation and the global height argument are separate. The length bound and the original sigma termination assertion remain open at this step.

## Verification

Run `python3 check-rail.py --lean LEAN_BINARY --mathlib BUILT_MATHLIB`, adding `--packages PACKAGE_DIRECTORY` for a separate package directory. The script follows the compatibility steps of the Anhinga checker, builds all 35 modules and checks 1,873 axiom reports including 69 new ones. Independent kernel replay passed on [4.33.1](checks/rail-4.33.1.log) and [4.34.1](checks/rail-4.34.1.log).
