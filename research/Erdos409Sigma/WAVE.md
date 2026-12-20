# A finite linear basis for divisors at the fifth-power boundary

For the divisor-sum iteration in [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2), [the preceding result](SAIL.md) produces long runs in the absence of both termination and a strict improvement in the growth exponent. Its algebraic recovery statement admits a linear strengthening.

## Theorem

Use a [sample](SigmaSailSample.lean) from that result with levels $M=M(j)$, starts $p=p(j)$, lengths $H=H(j)$ and ultrafilter $u$. Take **any** shifts $m=m(j)$ such that $H-m\to\infty$ along $u$. Form $S$ from the rational ultrapower elements represented by all positive divisors of 
$$
x_{p+m+i},\qquad i\ge 0\text{ fixed}.
$$
Each divisor can depend on the sample $j$. In particular $S$ includes the terms themselves. For **each** integer $h>0$ the following holds by [SigmaWave.window](SigmaWaveWindow.lean).

* There is one label $L=L(j)$ from lists of at most $M^{1/h}$ choices per level. Write $K$ for the field of rationals in the ultrapower which, for every $\epsilon>0$, can be read from lists of size at most $M^\epsilon$ given $(M,L)$. Each list membership is required along $u$.
* There is a **finite subset $D$ of $S$** linearly independent over $K$. Every element of $S$ is a linear combination of $D$ with coefficients in $K$ of logarithmic height $O(\log M)$. The implicit bound may depend on the coefficient.

The basis and label can depend on $m$ and $h$. The statement gives no uniform bound as $h$ increases. The same basis for indices $i=i(j)$ tending to infinity, a strict increase in the growth exponent, and termination remain open.

## Proof

1. [Encode](SigmaWaveIndex.lean) the label by its index in its list. Pair that index with $M^2$ to get a new level $R$ with $M^2\le R\le M^6$ eventually. The pair $(M,L)$ and the level $R$ determine each other on the samples. [Transfer subpower lists](SigmaWaveTransfer.lean) both ways. The [ordinary table field](SigmaWaveTables.lean) at $R$ is exactly $K$.
2. The bounded-height part $F$ of this table field consists of entries of height $O(\log R)=O(\log M)$. For any bounded-height family, algebraic independence over $F$ [implies independence over $K$](SigmaWaveIndependent.lean). Apply linear disjointness to the family of all monomials. Taking a transcendence basis of the finite set $T$ retained by algebraic recovery, we can [remove unbounded coefficients](SigmaWaveTrim.lean) from every algebraic dependence used to recover $S$.
3. Each observed divisor has a [natural representative](SigmaWaveValues.lean) at most $M^8\le R^5$. All lie in the relative algebraic closure of $F(T)$. The [lattice bound](SigmaBoxFinite.lean) and [preservation of independence](SigmaPinRank.lean) thus give a finite-dimensional span. [Select a basis from $S$ itself](SigmaWaveBasis.lean) and apply linear disjointness once more.

## Verification

Run [the checker](README.md#reproduction) with `--target SigmaWaveWindow`. The target depends on 2361 application modules and 916 pinned OpenAI Math modules. The [individual checks](checks/wave.log) cover ten new modules in Lean 4.34.1.
