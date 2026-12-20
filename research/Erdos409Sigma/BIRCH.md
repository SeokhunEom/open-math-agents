# Affine relations must vary at full quintic height

Take [Erdős 409 prime chains](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2) at levels $N$ tending to infinity along an ultrafilter. For each fixed length require the chain conditions throughout that prefix on a set belonging to the ultrafilter. Write $a_i,q_i$ also for the resulting elements of the rational ultrapower. They come from primes greater than $N$ with $a_i\equiv1\bmod12$ and $q_i\equiv2\bmod3$ satisfying
$$
X_i=a_i q_i^2\le N^5,\qquad X_{i+1}+1=(a_i+1)(q_i^2+q_i+1).
$$

Let $F$ be the field of [table constants](TABLES.md). Its elements have logarithmic height $O(\log N)$ and for each $k>0$ can be read on lists of size at most $N^{1/k}$ depending only on $N$, on a set in the ultrafilter. No lower bound on the number of possible initial states is required.

## Result

[**SigmaBirch.obstruction**](SigmaBirchPaper.lean#L622) gives a fixed $r$ for which infinitely many different patterns occur. At index $i$ consider all affine forms $f$ over $F$ on the $r$ consecutive pairs starting there. A [pattern](SigmaBirchPaper.lean#L125) records the answers to the tests
$$
f=a_{i+r},\qquad f=q_{i+r},\qquad f=c,\qquad q_{i+r}=cf\qquad(c\in F).
$$
In particular the linear relations among one and the entries of a block of $r+1$ pairs vary infinitely often. For fixed $r$ the coefficients in the tests range over the same field at every index. The result puts no numerical bound on $r$. An application to a family of samples still needs to force finitely many patterns or find a different contradiction. This leaves the signed difference question open.

## A finite estimate for affine predictions

[**SigmaLatch.switching**](SigmaLatchPaper.lean#L274) concerns pairs of primes between $M$ and $M^d$ with $q_i\equiv2\bmod3$ satisfying the same transition. Suppose $j$ pairs of rational affine forms on $r$ consecutive pairs suffice to predict the next pair, switching freely. The forms may depend on the chain. For **every** trial $(x,y)$ at every such block impose the [additional condition](SigmaLatchPaper.lean#L141)
$$
xy^2=a_{i+r}q_{i+r}^2 \quad\Longrightarrow\quad
y\in B\quad\text{or}\quad q_{i+r}/y\in B
$$
for one set $B$ of at most $k$ rationals. Then the length is bounded solely in terms of $d,r,j,k$. There is no restriction on the denominators of the forms.

For each listed value, one prime at most $M$ suffices to detect a failure to be a unit at any prime at most $M$. The actual base is a unit at all of them, so testing the trial base also tests its ratio to the actual base. On repeated intervals, [simultaneous denominator and size bounds](../Erdos409Tone/SigmaMastPaper.lean) and the finite set of local tests allow exact identification of the trial pair by unique factorization. This gives a linear recurrence, excluded by [the recurrence bound](../Erdos409Tone/SigmaTonePaper.lean).

## Why finitely many patterns would give both lists

1. By [algebraic dependence of any six coordinates](RANK.md), finitely many observations generate all the others up to algebraic closure. The [box argument](SigmaBirchPaper.lean#L602) gives finite linear rank over $F$. Use the least rank seen on arbitrarily long intervals. Inside suitable such intervals every block of some fixed width $r$ already spans the next pair.
2. With finitely many patterns at that width choose one pair of affine forms for each pattern that permits prediction. Every trial has denominators read on subpower lists. If its product agrees with the next state, [prime factorization](SigmaTableFactorRigidity.lean) makes either the trial base or its ratio to the actual base an element of $F$.
3. In each pattern, for each trial, a single constant suffices for this alternative. The last two affine tests transport the equality from a single instance to every block of the same pattern. The [two finite lists](SigmaBirchPaper.lean#L299) now specialize simultaneously on each fixed finite interval. Taking intervals longer than the bound gives the contradiction.

## Reproduction

Use the [pinned sources](README.md#reproduction) and retain the sibling directory `Erdos409Tone`. The [script](check_birch.py) checks the source hashes and expected axiom reports and runs kernel replay for 916 external modules and 1,509 applications.

~~~sh
python3 -u check_birch.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 4
~~~
