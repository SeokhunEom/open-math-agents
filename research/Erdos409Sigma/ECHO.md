# Replacing a family of prime coordinates

This is supplementary work on the [divisor-sum iteration](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination). Write $G(t)=t^2+t+1$. At a split with three distinct prime factors the two states are
$$
X=a(qr)^2,\qquad Y=(a+1)G(q)G(r)-1=by^2.
$$
The [power ratio criterion](PITCH.md) treated a stationary logarithmic slope. The next estimate allows a different, varying slope in each row.

## The aggregate bound

[**SigmaQuota.total**](SigmaQuotaTotal.lean). Work in an ultrapower $U$ of the rationals. Fix a sequence $M$ tending to infinity along its ultrafilter. All sample conditions below are required on sets in that ultrafilter. Write $h$ for logarithmic height on rational representatives, and take relative algebraic closures inside $U$.

There are a fixed [positive integer $d$](SigmaQuotaDegree.lean) and a multiplier $C\ge2$ (allowed to depend on the ultrafilter and $M$). Let $z$ be a finite list of parameters of height $O(\log M)$. Consider any finite ordered [family](SigmaQuotaFamily.lean) of rows as above.

* In each [row](SigmaQuotaCell.lean), $a,q,r$ are distinct primes in $[M,M^{1+1/d}]$, $y$ is a prime at least $M$ and $b$ is a positive integer.
* The parameters and all the $q_i$ together are algebraically independent over $\mathbb Q$.
* Write $E_i=\mathbb Q(z,q_j:j<i)$ and $H_i=\operatorname{acl}(E_i(q_i))$. The input $X_i$ belongs to $\operatorname{acl}(E_i)$. Both $a_i$ and $r_i$ are outside $\operatorname{acl}(E_i)$, with $r_i\in H_i$.

For every $\varepsilon>0$ there is an independent replacement $(z,c)$ for $(z,q)$ with the **same algebraic closure**. Each $c_i\neq0$ lies outside $\operatorname{acl}(E_i)$, generates $H_i$ up to algebraic closure over $E_i$, and satisfies
$$
\frac{q_i^{m_i}r_i^{n_i}}{c_i}\in\operatorname{acl}(E_i),\qquad
0<\max(|m_i|,|n_i|)\le216
$$
for integers $m_i,n_i$. Moreover
$$
\sum_i h(c_i)\ \le\ C\left(\sum_j\operatorname{cost}(z_j)+\varepsilon\log M\right).
$$
Here [cost](SigmaUltralogAll.lean) counts prime support with the local weights of the arithmetic Jacobian estimate. It is at most twice logarithmic height. For a positive integer it is at most the logarithm of its radical. The multiplier is independent of both list lengths and the chosen error. The replacement may depend on the error.

This does not bound the number of generators. A bound on the sum allows many small positive contributions. Controlling repeated splits beyond these hypotheses and proving termination remain open.

## Proof

Normalize differentiation by $Dq=q$ and require it to fix $E_i$. Then $Dr=sr$, where $s=Dr/r$, and $Da=-2(1+s)a$. All three rates are nonzero. The [extension is stable](SigmaQuotaHull.lean) under $D$.

1. **The three prime charts and an extra chart.** Fix $0<\eta<1$. Try to gain more than $\eta\log M$ in the arithmetic Jacobian estimate. The three prime charts already give $h(s)$. With an extra chart $x$, one can also gain [the height of $Dx/x$ minus the support cost of $x$](SigmaQuotaAdditional.lean). If every choice fails, then
   $$
   h(s)\le\eta\log M,\qquad h(Dx)\le4h(x)+\eta\log M\quad(x\in H_i).
   $$
   Each inequality holds on its own set of samples. The [unit chart at $x$ or $x+1$](SigmaQuotaLocal.lean) shows that $D$ preserves the ring of elements of $H_i$ integral at $y$. The [output chart](SigmaQuotaCritical.lean) forces $DY$ to vanish modulo $y$ since $y^2\mid Y$.

2. **A uniform correction.** Under these conditions [SigmaEcho.uniform](SigmaEchoUniform.lean) gives $Dc/c=m+ns$ for some $c\in H_i^\times$ with $h(c)\le C\eta\log M$ and the stated bounds on $m,n$. If $Dc=0$, then $s=-m/n$ for a member of a fixed finite set. The [rational slope argument](SigmaQuotaRational.lean) gives a full prime of gain in that case. The [single power gap](SigmaQuotaRoom.lean) suffices for this whole set. Thus $Dc\ne0$. By [exchange](SigmaQuotaExchange.lean), $c$ generates $H_i$ up to algebraic closure. The ratio $q^m r^n/c$ is fixed by $D$, hence algebraic over $E_i$ by [one-dimensional descent](SigmaPitchDescent.lean).

3. **The sum over all rows.** Above the unit threshold we can always choose $c=q$. At zero we can always gain at least zero. On an arbitrarily fine grid take [adjacent thresholds](SigmaQuotaApproximation.lean) with a gain at the lower one and a replacement at the upper one. The normalized rates [transform proportionally](SigmaQuotaTriangular.lean) in the corresponding coordinate direction and vanish in later directions. Apply [one determinant estimate](SigmaQuotaEstimate.lean) to the chosen charts simultaneously and absorb the grid errors and fixed charge into $\varepsilon\log M$. [Induction](SigmaQuotaRecovery.lean) gives equality of algebraic closures, and [transcendence degree](SigmaQuotaPreserve.lean) gives independence.

## Why the multiplier can be uniform

If the multiplier fails, take a sequence of failures at increasing multipliers. The [allowances tend to zero](SigmaEchoDwindles.lean), since $q$ itself gives a correction when the height allowance is large. Take a second ultrafilter on those failures. On the combined samples, write $T=\eta\log M$. It tends to infinity but is negligible against $\log M$. The elements in the combined field of height $O(T)$ form a differential field $F$ containing $s$, by the [height estimate](SigmaEchoControl.lean). They are integral at $y$. The powers of $X$ are [linearly independent](SigmaEchoIndependent.lean) over $F$.

In the intersection of the combined field with the valuation ring at $y$, a nonzero element of the $F$-span of $a^i q^j r^k$ with each exponent at most 72 has height at most
$$
216.216\log M+o(\log M).
$$
The [bound on the span](SigmaEchoBox.lean) keeps track of logarithmic denominators separately. Divisibility by the 217th power of any element vanishing at $y$ would force [at least $217\log M$](SigmaEchoExclude.lean) in the numerator. Hence [the contact argument](SigmaEchoResonance.lean) applies. In the case of a moving zero, divisibility comparability and the product rule supply a generator of the residue kernel. Its existence is no longer an extra hypothesis. This gives [a logarithmic relation](SigmaEchoDetect.lean) over $F$. The [single coefficient descends](SigmaEchoExtract.lean) with one bounded height multiplier, contradicting the sequence of failures.

## Reproduction

Use [the replay instructions](README.md#reproduction) with `--target SigmaQuotaTotal`. There are 1235 application modules in the import closure, including the target, plus the pinned OpenAI Math dependency. See the [individual checks](checks/echo.log) for the 65 new modules. The uniform correction alone can be checked with `--target SigmaEchoUniform`.
