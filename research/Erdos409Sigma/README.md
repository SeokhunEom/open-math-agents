# Moving prime powers in the σ(n) − 1 iteration

These supplementary Lean proofs address [Erdős 409, the σ(n) − 1 variant](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination). The termination problem and its steps R1.H2, R2.H1 and R2.H2 remain open here. These files use an external dependency and have a separate local verification path.

## What the estimates give

Let $y=\sigma(x)-1$ and let $W(x,y)$ be the product of the primes occurring exactly once in $y$ that do not divide $x$.

[**SigmaUltralog.transfer**](SigmaUltralogAll.lean#L1818) gives the following uniform estimate. Fix integers $k\ge 0$ and $t\ge 1$. There is a positive integer $C=C(k,t)$ such that, whenever

$$
x=m\prod_{j=1}^s p_j^{e_j},\quad
s\le k,\quad
\left(2m\prod_{j=1}^s p_j\right)^C<y,
$$

we have $y^{t-1}<W(x,y)^t$. Here $m>0$, the $p_j$ are distinct primes coprime to $m$, and the exponents are nonnegative integers. Both the primes and the exponents can vary. The cofactor $m$ may have arbitrarily many prime factors.

[**SigmaUltralog.fresh**](SigmaUltralogAll.lean#L1741) uses just $\omega(x)\le k$ and $(2\operatorname{rad}x)^C<y$. The constant is existential.

[**SigmaUltralog.direct**](SigmaUltralogAll.lean#L1911) starts from the hypotheses of [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). If a trajectory never visits a squarefree term, every such step has
$y=p c^2$, with $c>1$, $p\equiv1\pmod{12}$ prime, $p\nmid x$, $\gcd(p,c)=1$, and $(c^2)^t<y$.
The estimate does not force the size hypothesis along an arbitrary trajectory.

## Proof guide

1. Work in an ultraproduct of rational numbers at diverging scale $H$. Elements of height $o(H)$ form a relatively algebraically closed subfield. Apply the [OpenAI relative Jacobian bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/RelativeJacobian.lean) to a basis of logarithmic differentials, allowing the replacement of one entry independently at each place. [LogBasis.coeff](SigmaUltralogAll.lean#L452) bounds every resulting coordinate when total prime support has negligible logarithmic cost.
2. Choose the basis to include a basis of the differential span of the small field. Its remaining coordinate derivations kill that field. Distinct monomials modulo that field have distinct weights. Differentiating a shortest relation and subtracting a scalar multiple of it gives [algebraic independence](SigmaUltralogAll.lean#L694). Coprime integers of nonnegligible height satisfy the required monomial separation by cancellation in a rational quotient.
3. Put $z_j=p_j^{e_j+1}$. The more general [uniform bound](SigmaUltralogAll.lean#L1554) treats $d(y+1)=a\prod_j(z_j-1)$ for pairwise coprime $z_j>1$ and positive $a,d,y$. For fixed $k,t$, if $B\ge\max(4,a,d,\max_j\operatorname{rad}z_j)$ and $B^C<y$, then $y^t<y(\operatorname{rad}y)^t$. Negligible coordinates are absorbed into $a$. Each remaining chart has logarithmic determinant $\frac{y+1}{y}\frac{z_j}{z_j-1}$. At a prime dividing $y$, one can retain the denominator by choosing an index with unit $z_j$. With a single index, the extra loss is bounded by $\log(a+d)$.
4. [link_sigma](SigmaUltralogAll.lean#L1607) applies multiplicativity and the geometric sum identity. Removing the old support and all repeated prime factors gives the estimate for $W$. The unitary-divisor hypothesis forces the prime in $W$ to be the unique prime of odd multiplicity.

## Recurrent words of square cofactors

[**SigmaUltralog.recurrence**](SigmaUltralogRecurrence.lean#L744) starts with the exact hypotheses of R2.H2. If no iterate is squarefree, write each term as $x_i=c_i p_i^{e_i}$, with $c_i>1$ a square, $p_i$ an odd prime coprime to $c_i$, and $e_i>0$. Such choices exist. The conclusions below hold for every such choice.

Call a tail recurrent when each of its finite prefixes occurs again later. There is no bound on the delay. This includes nonperiodic words.

* If the labels $(c_i,\mathbf{1}_{e_i\ge 2})$ form a recurrent tail, all its exponents are one. For each $i$ on that tail, $p_i$ divides $\sigma(c_j)$ for some $j\ge i$, so the cofactors are unbounded.
* If just the $c_i$ form a recurrent tail, every finite prefix has arbitrarily late copies with all exponents one. All original cofactors are odd and both $p_i$ and $e_i$ are one modulo twelve. If the cofactors are bounded, exponents at least thirteen occur infinitely often.
* More precisely, for every $i$ in the second case, some $j,k\ge i$ satisfy $c_j=c_k$ and $x_{j+1}\equiv x_{k+1}\pmod{p_i}$ while $x_j\not\equiv x_k\pmod{p_i}$. If $p_i$ divides no later cofactor sum, this requires an index $h\ge i$ with $p_h\ne p_i$, $e_h\ge13$ and $\sigma(p_h^{e_h})\not\equiv p_h^{e_h}+1\pmod{p_i}$.

[The finite-state argument](SigmaUltralogRecurrence.lean#L68) lifts recurrence through transitions that can be read backwards uniquely. This works even when the next state is not determined by the current state and label. [The bound on powerful visits](SigmaUltralogRecurrence.lean#L350) gives at most two such visits in sufficiently late copies of any fixed block. Applying it to a block containing three disjoint occurrences of a given prefix yields [a copy with all exponents one](SigmaUltralogRecurrence.lean#L371). This proof leaves nonrecurrent words and the indicated recurrent alternatives open.

## Reproduction

The five files build in this order. The first three are the earlier public proofs of [three squared prime visits](SigmaVojtaAll.lean#L1136), [two visits of total exponent at least five](SigmaVojtaContinuation.lean#L1135) and [bounds on powerful visits](SigmaVojtaOrbit.lean#L1434). The fourth file is [SigmaUltralogAll.lean](SigmaUltralogAll.lean). The fifth is [SigmaUltralogRecurrence.lean](SigmaUltralogRecurrence.lean), which depends on the first three.

Use Lean 4.34.1 at commit **5045d0056413266e57c625dcd7c365b10e377c52**, [Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) with its cache or build products, and the [OpenAI Math checkout at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). Pass the directory containing OAI and the actual Lean binary. The checker uses a temporary build directory.

~~~sh
python3 -u replay.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 4
~~~

The checker verifies the file digests, rebuilds 871 OAI modules from source, compiles the five application modules with warnings as errors, compares the printed axiom sets with the files under [checks](checks), and runs leanchecker on the dependency modules and each application. It checks the exact module sets reported by leanchecker. The Lean source hashes are recorded in [applications.json](applications.json) and [sources.json](sources.json). The [OpenAI Math license](LICENSE.OAI) and source attributions accompany this material.
