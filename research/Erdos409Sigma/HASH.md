# Affine congruences on sets of integer points

[**SigmaSieveHash.affine_selection**](SigmaHashMain.lean) is a finite selection theorem for sets in any fixed dimension $m\ge 2$. It is designed for use with the prime chains in Erdős 409. This theorem itself uses only Mathlib and assumes no primality of the coordinates.

## Statement

Call a nonempty finite family $S$ of distinct vectors in $\mathbb N^m$ **sparse at $(d,k)$** if each nonzero polynomial over $\mathbb Q$ of degree at most $d$ in each variable vanishes on at most $|S|/k$ vectors. We take $k>0$. The polynomial may depend on $S$, with no height restriction.

Fix a coordinate $h$ and nonnegative integers $E,a$. There exists a positive integer $K$ with the following property. Given any $d\ge 0$ and $k\ge 1$, there are $D,L,N_0$ such that for all $N\ge N_0$ and all such families $S$, assume

* all coordinates are at most $N^E$,
* $|S|^{K+1}\ge N^K$,
* $S$ is sparse at $(D,L)$.

Then there is a squarefree $Q$ with $1<Q\le N$ and $Q^{a+1}\ge N^a$, together with a subfamily $S'$ sparse at $(d,k)$, such that

$$|S|\le 8^K Q |S'|,\qquad |S'|^{K+2}\ge N.$$

Every prime $p$ dividing $Q$ satisfies $p^a\le N\le p^{K+2}$. There exist nonnegative integers $b,c_j<Q$ with $c_h=1$ such that

$$Q\mid b+\sum_j c_j x_j \qquad (x\in S').$$

See the [full conclusion](SigmaHashNormalize.lean) and [equation](SigmaHashLift.lean). The exponent $K$ is fixed before the output degree and sparsity are chosen. The original termination question and the higher range of the [six-transition problem](STARTS.md) remain open.

## Why the polynomial tests can be handled simultaneously

Start with the rows of monomial values through degree $d+c$ in each variable, with $n=(d+c+1)^m$ entries. [Pack](SigmaPaintPack.lean) disjoint bases until the remaining rows lie on one hypersurface. Initial sparsity allows us to discard these remaining rows at a cost of at most half the family.

With $t>0$ bases, choose an integer matrix with the same vanishing full minors that minimizes the positive product of the absolute determinants on those bases. Color each row by its residue vector modulo two. If a set of $s$ rows has rank $r$ modulo two, a [column operation and row division](SigmaPaintMove.lean) preserves the vanishing minors and changes the determinant product by a factor at most $2^{rt-s}$. Thus [minimality](SigmaPaintBalance.lean) gives $s\le rt$. A [basis extension](SigmaPaintTransfer.lean) also shows that the rank of each set of colors is at most the rational rank of the original rows.

For a nonzero polynomial of degree at most $d$ in each variable, all its multiples by polynomials of degree at most $c$ in each variable vanish on its zero set. This gives a [rank loss](SigmaPaintDefect.lean) of at least $(c+1)^m$. Consequently the union of the colors met by that zero set contains at most $t(n-(c+1)^m)$ rows. Choosing $c\ge 8kmd$ gives the [desired bound](SigmaPaintCompress.lean) of $1/(8k)$ of the retained rows. There are now only finitely many tests, independent of $N$.

## How the prime is selected

The inverse sieve step is inspired by [Miguel N. Walsh, The inverse sieve problem in high dimensions](https://arxiv.org/abs/1105.1551). The [finite argument here](SigmaHashInverse.lean) uses an elementary greedy sample and a bound on collisions between distinct points.

Write $B=16^u$ and fix $j\ge 1$. The [reciprocal prime sum](SigmaHashSupply.lean) on $B^j<p\le B^{j+1}$ is at least $1/(64(j+1))$ for large $u$. For each prime group the $M$ points by their vector modulo $p$. A cell is light if it has at most $M/(A p)$ members, where $A$ is a fixed constant depending on the tests.

Suppose every prime in the interval leaves fewer than half the points in light cells. Greedily select a small sample. Each time a point agrees modulo $p$ with a distinct sample point we mark that prime for it, counting the prime just once. [Double counting](SigmaHashGreedy.lean) forces the average number of marks to grow at least linearly in the sample size. Each pair of distinct points collides for only a bounded number of primes, by the height bound. This controls the subtraction for marks already made.

[Pigeonhole interpolation](SigmaHashPigeon.lean) supplies a nonzero polynomial with small integer coefficients vanishing on the sample. For many points the product of the marked primes exceeds the evaluation bound, so the polynomial [vanishes exactly](SigmaHashForce.lean) on those points. The sample size grows linearly in the degree while the number of coefficients grows at least quadratically. Thus fixed degree and sparsity conditions give a contradiction and [a suitable prime exists](SigmaHashScaleUp.lean).

## Taking the slice

Discard the heavy cells for that prime. Choose the intercept and slopes of an affine equation modulo $p$ uniformly, fixing the distinguished coefficient to one. Each point lies on the equation with probability $1/p$. Two distinct residue cells have joint probability at most $1/p^2$ by [solving for a pivot](SigmaHashPivot.lean). The [variance estimate](SigmaHashVariance.lean) on light cells gives one equation for which all color tests have sufficiently small error. [One step](SigmaHashOnce.lean) keeps at least $1/(8p)$ of the input points while preserving the prescribed output sparsity.

[Iterate](SigmaHashIterate.lean) on the disjoint intervals $B^j<p\le B^{j+1}$ for $1\le j\le r$, setting the successive input requirements in reverse order. The Chinese remainder theorem [combines the equations](SigmaHashCRT.lean) while preserving $c_h=1$. The accumulated modulus lies between $B^{r(r+1)/2}$ and $B^{r(r+1)/2+r}$. Taking $r$ large in terms of $a$ and [fitting the base to $N$](SigmaHashExponent.lean) gives the announced exponents.
