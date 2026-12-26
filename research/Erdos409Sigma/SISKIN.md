# An obstruction for powers in a polynomial recurrence

Work over a field with a valuation into any linearly ordered commutative group with zero. Write |·| for the valuation. Choose 0 < |q| < 1 and nonzero aᵢ with any two distinct sizes separated by at least the factor |q|⁻². Let cᵢ and sᵢ have absolute value one. Put Gₑ(T) = 1 + T + … + Tᵉ.

[Theorem](SigmaValuationChain.lean#L743). No sequence of polynomials Pᵢ with positive integer exponents eᵢ can satisfy, for all i,

    aᵢ₊₁ cᵢ₊₁ X Pᵢ₊₁(X)^{eᵢ₊₁} + 1 = sᵢ (q aᵢ X − 1) G_{eᵢ}(Pᵢ(X))

with bounded eᵢ deg(Pᵢ) and |Pᵢ(0)| = |G_{eᵢ}(Pᵢ(0))| = 1.

## Proof

At radius z > 0, consider the largest index attaining the maximum of |pⱼ| zʲ. It [adds under products](SigmaValuationChain.lean#L214) because the last maximizing pair gives a unique largest summand in the relevant coefficient. The [geometric sum](SigmaValuationChain.lean#L622) and the final power have the same maximum and the same last maximizing index. When that index is zero, the extra condition on the constant term rules out cancellation.

This allows the [coefficient comparison](SigmaValuationChain.lean#L730) to pass from one power to the next. Among the radii 1/|q aⱼ| and times i for which the norm of aᵢ X Pᵢ^{eᵢ} is at least one, minimize the last maximizing index of the power. A step with |q aᵢ| z < 1 would decrease it. The separation assumption then forces [eventually constant sizes](SigmaValuationChain.lean#L469) of aᵢ. On this tail, descent gives [norm one at radius 1/|aᵢ|](SigmaValuationChain.lean#L490), whereas the norm at radius 1/|q aᵢ| [grows by |q|⁻¹ going backwards](SigmaValuationChain.lean#L510). Comparing the two radii contradicts bounded degree.

This theorem supplies the polynomial part of a high prime power argument for Erdős 409. A separate argument is needed to produce such a recurrence from a hypothetical orbit.

## Verification

Run `python3 check-siskin.py --lean LEAN_BINARY --mathlib BUILT_MATHLIB`, adding `--packages PACKAGE_DIRECTORY` if needed. The source imports only Mathlib. Both [4.33.1](checks/siskin-4.33.1.log) and [4.34.1](checks/siskin-4.34.1.log) checked the identical source, all 53 axiom reports and an independent kernel replay.
