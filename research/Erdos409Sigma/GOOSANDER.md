# Radical residues and Euler derivatives in several variables

For a field K of characteristic zero and a finite set I with at least two elements, put

> B = ∏ᵢ (cᵢ Xᵢ^(nᵢ) − 1), with cᵢ ≠ 0 and nᵢ ≥ 1.

Suppose B divides Y + 1. Every polynomial divisor R of Y is congruent to a nonzero constant modulo B. This is [SigmaRhodonite.specialize](SigmaEulerBlock.lean#L284). Over an algebraic closure, restrict to a hyperplane given by a root of one of the coordinate factors. There Y equals −1, so R is a constant unit. Hyperplanes from distinct coordinates meet, which forces a common constant even for parallel hyperplanes. The residue descends to K. Two directions matter here. For example, in one variable Y = −X² and B = X² − 1 allow R = X, with distinct residues at ±1.

When Y is nonconstant, the [polynomial radical](SigmaEulerBlock.lean#L330) is nonconstant as well. Its difference from the common residue is therefore a nonzero multiple of B. The radical has no coordinate divisor by [SigmaChrysocolla.radical_avoids](SigmaEulerBlock.lean#L576).

## Removing coordinates

Write Eᵢ = Xᵢ ∂/∂Xᵢ. Let S be squarefree with Xᵢ ∤ S. Every ideal containing S and Eᵢ S contains a nonzero polynomial independent of Xᵢ. The [elimination lemma](SigmaEulerBlock.lean#L524) treats Xᵢ as the univariate variable and the remaining polynomial ring as the coefficient ring.

A separate [monomial lemma](SigmaEulerBlock.lean#L652) shows that an ideal stable under all Eᵢ contains each monomial of each of its elements. To isolate a chosen monomial, remove each other exponent vector using a coordinate on which it differs. Subtracting the unwanted exponent times the polynomial from its Euler derivative kills that exponent while preserving the chosen coefficient up to a nonzero scalar. In particular, an ideal containing S as above and stable under these derivatives contains [a monomial omitting Xᵢ](SigmaEulerBlock.lean#L682).

These polynomial results support a partial bound for the radical of a divisor-sum iterate. The termination question remains open.

## Verification

Run `python3 check-goosander.py --lean LEAN_BINARY --mathlib BUILT_MATHLIB`, adding `--packages PACKAGE_DIRECTORY` for a separate Lake packages directory. The same Mathlib-only file passed strict builds, 52 axiom checks and independent kernel replays with [Lean 4.33.1](checks/goosander-4.33.1.log) and [Lean 4.34.1](checks/goosander-4.34.1.log).
