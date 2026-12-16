# Four successive gaps in the square bases

Let $N\ge 8^{2048}$ and let $q_i,a_i$ be distinct primes above $N$ with $q_i\equiv 2\bmod 3$, $a_i\equiv 1\bmod 12$ and $a_iq_i^2\le N^5$. Use these conditions at every index from 0 to $K$. Write $\Phi(T)=T^2+T+1$. Assume
$$a_{i+1}q_{i+1}^2+1=(a_i+1)\Phi(q_i)\quad (0\le i<K).$$

**[SigmaOffset.large](SigmaOffsetLarge.lean)** proves that if $K=4$, at least one of the four gaps satisfies
$$|q_{i+1}-q_i|^{2048}>N.$$
The same test can be applied to any four consecutive transitions. No assumption is made on the cofactor gaps. The exponent is chosen for a simple height bound. The theorem still allows long chains with large gaps and does not prove termination.

## From sampled values to cubic polynomials

Take an integer $R\ge 8$ with $R^{2048}\le N$. Suppose all four gaps have absolute value at most $R$. The first two gaps give a [small integral cubic model](SigmaAffineWitness.lean) for $a_0$ using the method in [AFFINE.md](AFFINE.md). In particular, $x a_0=P_0(q_0)$ where $x$ is nonzero and the four coefficients of $P_0$, as well as $x$, have absolute value at most $R^{512}$.

Write $w_i=q_i-q_{i+1}$. Expand
$$ (P_i(Y+w_i)+x)\Phi(Y+w_i)-x = z_0 + z_1 Y + Y^2 P_{i+1}(Y). $$
The [integral expansion](SigmaOffsetExpansion.lean) increases the exponent bound on the coefficients by [at most 20](SigmaOffsetShifted.lean). At the actual sample $Y=q_{i+1}$ the expression is divisible by $Y^2$. Since $|z_0|,|z_1|<q_{i+1}$, [both remainders vanish](SigmaOffsetDigits.lean). We obtain $P_{i+1}(q_{i+1})=x a_{i+1}$ and a [polynomial identity](SigmaOffsetExact.lean). The last two transitions require no extra samples.

## Rigidity of the four translations

**[SigmaOffset.rigid](SigmaOffsetRigidity.lean)** works for arbitrary rational polynomials $F_0,\ldots,F_4$ of degree at most three and even integral shifts $w_i$. Suppose
$$ (F_i(T)+1)\Phi(T)-1=F_{i+1}(T-w_i)(T-w_i)^2. $$
Then $F_0=-T$. Applying this to $F_i=P_i/x$ gives $a_0=-q_0$, which is impossible.

Here is the rigidity argument. Write $F_i(T)=-T+A_i+B_iT+C_iT^2+D_iT^3$. Let $M$ be the largest 2-adic norm among the sixteen deviations on the **first four** rows. Suppose $M>0$ and write $\equiv$ for equality modulo terms of norm strictly less than $M$. Each shift has norm less than one.

* [Coefficient comparison](SigmaOffsetJump.lean) and [elimination](SigmaOffsetEliminate.lean) give $A_i\equiv0$ for $0\le i\le3$. The constant term is multiplied by 3, a unit. The other terms contain a shift and a bounded deviation of the input. A second elimination gives $B_i\equiv0$ for $0\le i\le2$.
* The [remaining recurrences](SigmaOffsetHigh.lean) give $B_{i+1}\equiv B_i+C_i+D_i$, $C_{i+1}\equiv C_i+D_i$, $D_{i+1}=D_i$ for $0\le i\le2$.
* Thus $C_0+D_0\equiv C_1+D_1\equiv0$ and $C_1\equiv0$. This kills $D_1$ and then all sixteen deviations modulo the same open ball. That [contradicts maximality](SigmaOffsetFour.lean).

The fifth polynomial was never included in the maximum, so its coefficients need no size assumption. The application to actual samples is [SigmaOffset.obstruct](SigmaOffsetObstruct.lean).

## Reproduction

The [standalone checker](check-offset.py) verifies 67 modules using Mathlib. It checks source hashes, the exact axiom reports and kernel replay. Run it with the paths to a matching Lean binary and built Mathlib checkout.

~~~sh
python3 check-offset.py --lean /path/to/lean --mathlib /path/to/mathlib
~~~

When Mathlib shares a packages directory with its dependencies, add the option for the packages directory as in [TURNING.md](TURNING.md). For Lean 4.33.1 the checker makes [two digest-checked proof edits](check-offset.py) in a temporary directory. It closes two definitional equalities on finite indices explicitly and uses the older directional coprimality lemma. The axiom report for the digit-size lemma additionally lists Classical.choice in that toolchain. See the [4.33.1 standalone log](checks/offset-4.33.1.log) and the [full Lean 4.34.1 research log](checks/replay-offset.log).
