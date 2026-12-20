# Integral polynomial trajectories over growing intervals

This extends the [single-parameter result](GALE.md) for [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) to **varying indices**. The algebraic hypothesis on the first value is retained.

## Result

Work along an ultrafilter on samples indexed by $i$, with level $M\to\infty$. Call a nonnegative integer sequence *subpower* if $b^d\le M$ eventually along the ultrafilter for every fixed $d$. An object is *listed* if, for every positive integer $d$, it occurs along the ultrafilter in lists depending only on the level, with cardinality at most $M^{1/d}$. Let $F$ be the [field](SigmaTablesConstants.lean) of listed rational germs of logarithmic height $O(\log M)$.

Suppose the starting value $x_0$ of an integer sequence is [broad](SigmaTablesBroad.lean) and has logarithmic height at most $(k+o(1))\log M$ for a fixed natural number $k$. The entire sequence may depend on the sample. Assume
$$
 x_0\in E=\operatorname{acl}(F(T)), \qquad 0<T\le M^{1+o(1)}
$$
for an integer sequence $T$. Take relative algebraic closure in the rational ultrapower.

By [SigmaFoam.program](SigmaFoamProgram.lean), there exist a positive subpower modulus $D$ and a listed integer polynomial $P_0$ of degree at most $k$ such that $t=\lfloor T/D\rfloor$ is broad and $P_0(t)=x_0$. They can be fixed **before** choosing the horizon.

For any subpower length $m$, assume that all inputs $x_j$ for $0\le j\le m$ have every prime factor above $M$ and each pair $(x_j,x_{j+1})$ meets the [boundary row hypotheses](SigmaSailShapes.lean). For any subpower radius $L$, there is one listed integer $w$ such that the following properties hold simultaneously along the ultrafilter.

* Starting at $P_0$, iterate a [fixed function](SigmaTideMachine.lean) with parameter $w$. At every step through $m+1$, $P_j(t)=x_j$, the polynomial has degree at most $k$ and the closed complex disk of radius $L$ around $t$ contains no root.
* Each input through $m$ has a [factorization](SigmaFoamTrace.lean) $P_j=A(QR)^2$ in integer polynomials with the prescribed prime values at $t$. The choices are $R=1$, $R=Q$, or three distinct prime factors. The transition applies the usual geometric sums on these factors, then subtracts one.
* At the varying index $m$, **all divisors** of $x_m$ and the next term $x_{m+1}$ belong to the original field $E$, by [SigmaFoam.recover](SigmaFoamRecover.lean).

This does not prove that a suitable $T$ exists for every sampled orbit. It does not give an effective algorithm for finding a program from numerical observations. Termination remains open.

## Argument

1. [Regular coefficients](SigmaFoamRegular.lean). With $P$ denoting differentiation in the broad parameter, the [height drop](SigmaGaleDrop.lean) preserves subpower denominators. Apply it to successive derivatives. Divide coefficients by the corresponding fixed integers and recover the constant term by subtraction. Thus every coefficient of the starting polynomial has subpower denominator. [Clear them](SigmaFoamClear.lean) by a common subpower $D$. Substitute $X\mapsto (T\bmod D)+DX$ and use integrality of the sampled value to clear the final constant term. [The quotient](SigmaFoamQuotient.lean) still avoids lists of cardinality at most $M^{1-\delta}$ for every fixed $\delta>0$.
2. A [listed polynomial of bounded degree](SigmaFoamListed.lean) evaluated at $t$ gives an element algebraic over $F(t)$ whenever the value has logarithmic height $O(\log M)$. This uses [removal of unbounded coefficients](SigmaWaveTrim.lean). By [one-step recovery](SigmaGaleProcess.lean), the input primes are polynomial values as well. Agreement at $t$ implies [identity of the polynomials](SigmaFoamIdentity.lean) since otherwise a bounded list of roots would contain $t$. The same test detects the multiplicities.
3. For $fg\in\mathbb Z[X]$ and integral $g(t)$, the [content formula](SigmaTideContent.lean) gives $g(t)f\in\mathbb Z[X]$. Each coefficient denominator of $f$ divides $g(t)$. All these denominators are [at most $M$](SigmaFoamBound.lean), whereas every prime factor of the complementary value exceeds $M$. This recovers [integer coefficients](SigmaFoamSplit.lean) for all the prime polynomials.
4. If a disk of radius $R$ is free of roots of the current state, the next disk of radius $R-3$ is [also free of roots](SigmaTideMotion.lean). Indeed at distance at least three from all its roots a nonconstant integer polynomial has modulus at least three. Geometric sums then have modulus large enough that subtracting one cannot give zero. On a root-free disk of radius at least two, an integral factor taking a prime value at the center is [a prime polynomial](SigmaTidePrime.lean). Orient the signs using positivity at $w$. [Uniqueness up to swapping](SigmaTideSwap.lean) makes the successor deterministic, and [degree cannot increase](SigmaTideDegree.lean).
5. Round the real parts of the starting roots down to integers and adjoin zero. A nearest element of this set is [listed](SigmaFoamNodes.lean), so its distance from $t$ [exceeds every subpower length](SigmaFoamFar.lean). Move it toward $t$ by $3(m+1)+2$ to obtain [one listed sign parameter](SigmaFoamCenter.lean). If a first failure occurred, its index would also be subpower. The polynomial computed there is listed and still has bounded degree. Steps 2–4 apply at this very index, contradicting failure. See the [varying-horizon proof](SigmaFoamWindow.lean) and [the trace theorem](SigmaFoamProject.lean).

## Verification

Follow the [replay instructions](README.md#reproduction) with `--target SigmaFoamRecover`. This target has 2,523 application dependencies including itself and 916 OpenAI Math dependencies. The [individual check record](checks/foam.log) covers the 48 new applications in Lean 4.34.1.
