# Uniformly many possible partners for two squared primes

Fix a prime $q$. Across all putative counterexamples to [Erdős 409, step R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2), how many distinct primes $r\ne q$ can occur in a long constant block of the form $q^2r^2$?

[Theorem SigmaAxle.direct](SigmaAxleAll.lean#L1123) gives an absolute upper bound $M$ independent of $q$. More precisely, there are sets $L(q)$ of size at most $M$ and a single nonzero $P\in\mathbb Q[X,Y]$ with the following property. As in [the preceding result](SPOKE.md), put $c=q^2r^2$, write $\Delta=\sigma(c)-c$, and require the [repeated part](SigmaSpokeAll.lean#L275) of the orbit terms to equal $c$ for at least $2\Delta$ consecutive terms. Then $r\in L(q)$, $q\in L(r)$ and $P(q,r)=0$.

The bound applies across starting values, locations and block lengths. It counts partners, so repeated occurrences of the same pair do not use up the bound. The proof gives neither an explicit $M$ nor termination.

## Arithmetic statement

Write $s=q+r$, $m=qr$ and

$$
D=(s-1)m+s^2+s+1,\qquad E=m^2-1.
$$

For distinct primes, $D=\Delta$. The [underlying condition](SigmaAxleAll.lean#L413) only requires distinct integers $q,r>1$ and $\mathrm{rad}(D)\mid E$. The [polynomial constraint](SigmaAxleAll.lean#L812) and [uniform fibre bound](SigmaAxleAll.lean#L1055) hold for this larger set. [Two periods of translation](SigmaSpokeAll.lean#L1620) give the condition for the orbit.

## Five pairs of logarithmic differentials

At an algebraically independent pair, take the basis $d\log q,d\log r$. For each row of the table, the right column is $DE$ times the [determinant of its logarithmic differentials](SigmaAxleAll.lean#L564). Write $T=m+2s+1$.

| Coordinates | Scaled determinant |
| --- | --- |
| $q,r$ | $DE$ |
| $q,E$ | $2m^2D$ |
| $D,r$ | $E(qT+m(s-1))$ |
| $q,D$ | $E(rT+m(s-1))$ |
| $D,E$ | $2m^2(q-r)T$ |

[Polynomial elimination](SigmaAxleAll.lean#L88) proves over any commutative ring that the simultaneous vanishing of all five expressions implies $10752(q+1)=10752(r+1)=0$. Consequently their common divisor over the integers divides $10752g$ with $g=\gcd(q+1,r+1)$. This controls the loss at each finite place, including the tangency at $q=r=-1$.

Use the first row at infinity. At each finite place [choose a row](SigmaAxleAll.lean#L294) with maximal absolute value of its scaled determinant. All entries are supported on the primes dividing $mDE$, so the [lower bound for the sum over places](SigmaAxleAll.lean#L375) is

$$
G=\log(DE)-\log(10752g)-\log\mathrm{rad}(mDE).
$$

Here $\mathrm{rad}(mDE)\le mE$, and $(s+2)m\le 2D$. The [bound on the shifted gcd](SPOKE.md) gives $g^{10}\le C(s+2)^9$. Thus $G\ge \tfrac1{10}\log(s+2)-O(1)$ by [SigmaAxle.saving](SigmaAxleAll.lean#L437).

If the pairs escape every nonzero rational polynomial, choose a sequence eventually avoiding each one. The two coordinates in the rational ultrapower are algebraically independent, of bounded height relative to $\log(s+2)$. The [relative Jacobian bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/RelativeJacobian.lean) gives [the incompatible upper bound](SigmaAxleAll.lean#L666) $G\le O(1)+\tfrac1{20}\log(s+2)$. The diagonal argument in [SigmaAxle.closed](SigmaAxleAll.lean#L812) therefore yields one polynomial valid everywhere.

## Exceptional fibres

For all but finitely many $q$, the one-variable polynomial $P(q,Y)$ is nonzero and has uniformly bounded degree. For each exceptional $q$, [a separate argument](SigmaAxleAll.lean#L964) bounds $r$. All primes dividing $D$ divide $q^8-1$. With $A=q^2+q+1$ the identity

$$
(2(q+1)r+A)^2-4(q+1)D=A(A-4(q+1))
$$

has nonzero right side. The [support form of abc](SigmaSpokeProof.lean#L99) bounds the square root on the left in terms of $q$ alone. Combining the finitely many exceptional bounds with the ordinary polynomial degree bound yields the uniform result.

## Independent check

Use the Lean 4.34.1 binary, built Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612 and the lean directory of [OpenAI Math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). Run the following from this directory.

```sh
python3 check-axle-proof.py --lean "$LEAN" --mathlib "$MATHLIB" --oai-root "$OAI_ROOT"
```

The checker verifies the source manifest, compiles the 916 external modules and four local modules in a new directory, compares all axiom reports and runs kernel replay. The [log](checks/axle-proof.log), [auxiliary reports](checks/SigmaAxleTools.axioms.txt) and [application reports](checks/SigmaAxleAll.axioms.txt) accompany the proof. This research uses the additional OpenAI Math modules and Lean 4.34.1.
