# A logarithmic length bound for prime chains satisfying linear recurrences

This is a standalone Mathlib result for the [sigma termination variant of Erdős 409](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination). The [Lean file](SigmaRecurrencePure.lean) has no project imports.

## Theorem

Fix an order $r\ge1$. There is a positive integer $C_r$ such that, for every sufficiently large $B$, the following holds. Take a sequence of pairs of natural numbers $(a_i,q_i)$ satisfying

$$
a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1)\qquad (0\le i<L).
$$

Assume both coordinates are primes greater than $C_r$ for $0\le i\le L$, and both are bounded by $B$ through index $L+r-1$. Suppose each coordinate satisfies a linear recurrence of order $r$ over the rationals for $0\le i<L$:

$$
a_{i+r}=\sum_{j=0}^{r-1}c_j a_{i+j},\qquad q_{i+r}=\sum_{j=0}^{r-1}b_j q_{i+j}.
$$

The coefficient vectors are arbitrary, fixed over the indicated steps. They may vary with the chain and have no height bound. Then
$$
L<C_r(1+\lfloor\log_2 B\rfloor).
$$

See [SigmaRecurrencePure.logarithmic](SigmaRecurrencePure.lean#L1301) with $d=r-1$ and [the recurrence convention](SigmaRecurrencePure.lean#L946). No residue conditions, coprimality assumptions or lower bounds on the growth rate enter the theorem. Deducing a recurrence from the transition alone remains open.

## From integer boxes to polynomial samples

Consider the companion matrix $M$ of one recurrence, acting on the first $r$ entries as a column $x$. Suppose the available interval is sufficiently long, a fixed multiple of $1+\lfloor\log_2 B\rfloor$.

1. A complex number of algebraic degree at most $r$ that solves a monic integer polynomial with all coefficients of magnitude at most one belongs to a finite set depending only on $r$. Indeed all conjugates have norm at most two by Cauchy's bound, so its monic integral minimal polynomial has bounded coefficients. Let $s$ be one more than the size of the set and $p=s!$.
2. For any stride $1\le t\le s$ consider $m=2r(1+\lfloor\log_2 B\rfloor)$ consecutive vectors at that stride starting at $x$. Their $2^m$ subset sums take at most $(mB+1)^r$ values. For large $B$ two coincide. Subtract and orient the difference. This [gives a monic relation](SigmaRecurrencePure.lean#L801) $P_t(M^t)x=0$ with coefficients in $\{-1,0,1\}$.
3. The generator of the annihilator ideal of $x$ has degree at most $r$ by Cayley–Hamilton. Every nonzero root $\lambda$ of this generator now has $\lambda,\ldots,\lambda^s$ in the finite set from step 1. Two powers agree, so $\lambda^p=1$. [Accounting for multiplicity](SigmaRecurrencePure.lean#L611) gives $M^r(M^p-I)^r x=0$.
4. After skipping the first $r$ positions, the [binomial expansion](SigmaRecurrencePure.lean#L917) on any residue class modulo $p$ terminates. Each coordinate on that class is polynomial in the block index with degree at most $r$. This period is common to both sequences. Sampling enough points makes each transition an identity of polynomials. The last phase returns to the first with its argument translated by one.

## An obstruction in every polynomial degree

[**SigmaTranslatedPrimePure.impossible**](SigmaRecurrencePure.lean#L414) works for any such [cycle of $p$ phases](SigmaRecurrencePure.lean#L291). Put $X_i=A_i Q_i^2$ for the state polynomial and assume $X_0$ is nonconstant. Each coordinate takes prime values above $p+1$ at the integers $0,\ldots,p$. Positivity of these samples also gives the initial nonconstancy in the application above.

* The state degree $D$ is preserved. The absolute leading coefficient cannot decrease and would increase strictly at a constant coordinate. Translation leaves it unchanged, so every coordinate is nonconstant, $D\ge3$, and the leading coefficient is the same at every step.
* The change $X_{i+1}-X_i=A_i Q_i+A_i+Q_i^2+Q_i$ contributes to the coefficient of degree $D-1$ only through degree-one coordinates. After dividing by the common leading coefficient, each linear coordinate contributes the reciprocal of its slope. Summing over one period, [translation gives exactly $D$](SigmaRecurrencePure.lean#L393).
* The slope of a linear coordinate is a nonzero integer by evaluation at zero and one. For slope of magnitude $k\le p$, the first $k+1$ values include a multiple of $k+1$, contradicting primality above $p+1$. Hence the sum over at most $2p$ contributions is [at most two](SigmaRecurrencePure.lean#L369). This is impossible.

## Verification

Use either matching Lean and Mathlib checkout with its build products. Copy the file to the root of that checkout, then run

~~~sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o SigmaRecurrencePure.olean SigmaRecurrencePure.lean
lake env bash -c 'LEAN_PATH=".:$LEAN_PATH" leanchecker --verbose SigmaRecurrencePure'
~~~

The two logs give the source digest, Lean build, 58 axiom reports and kernel replay for the same file.

* [Lean 4.33.1](checks/lean-4.33.1.log) with [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)
* [Lean 4.34.1](checks/lean-4.34.1.log) with [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)
