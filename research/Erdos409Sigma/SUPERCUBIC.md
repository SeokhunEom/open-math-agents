# Uniform supercubic growth in the absence of a squarefree iterate

Let $x_0=n>1$ and $x_{i+1}=\sigma(x_i)-1$. Assume the unitary divisor condition in [Erdős 409, step R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). For all $i$, if $x_i=ab$ and $\gcd(a,b)=1$, then $a\bmod 12\in\{0,1,4,9\}$.

[**SigmaSupercubic.orbit**](SigmaSupercubicAll.lean#L290) proves the following statement. For each positive integer $C$ there is a threshold $J$ independent of $n$ such that either some $x_i$ is squarefree or

$$x_j>Cj^3\qquad(j\ge J).$$

Consequently, [a single infinite subsequence](SigmaSupercubicAll.lean#L317) with bounded $x_j/j^3$ suffices for the conclusion of R2.H2. This leaves open whether a nonsquarefree orbit obeying the residue condition can grow faster than every fixed multiple of $j^3$.

## Counting many short pieces at once

At level $N$, a [chain](SigmaSieveAll.lean#L1614) consists of pairs $(q_i,a_i)$ of distinct primes exceeding $N$ with $a_i\equiv 1\bmod 12$, $q_i\equiv 2\bmod 3$, $a_i q_i^2\le N^5$, and

$$a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1).$$

Fix $D>0$. For one chain of arbitrary length, [SigmaCubicDensity.total](SigmaCubicDensityAll.lean#L161) bounds the number of indices with $a_i q_i^2\le DN^3$ by $o(N)$ uniformly. The key estimate for actual orbits is stronger in a different direction. It counts separate pieces even when the full orbit between them does not have this shape.

Consider a [family](SigmaCubicFamilyAll.lean#L19) of chains with six transitions. Bound both coordinates by $DN$ in columns $0,\ldots,5$. For each fixed column $0,\ldots,3$, require distinct pairs across the family. [SigmaCubicFamily.count](SigmaCubicFamilyAll.lean#L77) gives $o(N)$ chains. Explicitly, for any fixed natural number $k$, at every sufficiently large level the family size $s$ satisfies $ks<N$. A family violating this estimate yields one sample in which the four overlapping triples admit [incompatible derivations](NOFRAMES.md).

For a strictly increasing sequence, pieces beginning at distinct indices have distinct values in each fixed column. Thus [the family bound applies](SigmaCubicFamilyAll.lean#L110) to any selection of such pieces. If the final value is at most $DN^3$, both prime coordinates are at most $DN$ throughout, since each exceeds $N$.

## Counting slow blocks in an orbit

Suppose there is no squarefree term. Each term is composite and the orbit increases strictly. Partition $[2048N,4096N]$ into $256N$ consecutive blocks of eight steps. Assume $x_{4096N}\le DN^3$ and take $N$ sufficiently large in terms of $D$.

If $N(x_{b+8}-x_b)<x_b$, [the first six transitions](SigmaSupercubicAll.lean#L145) of the block starting at $b$ form a chain. Indeed a divisor $d>1$ of $x_i$ gives $x_i\le d(x_{i+1}-x_i)$. Thus every nontrivial divisor through offset seven exceeds $N$. A square at any of the first seven positions would yield an even successor. The residue condition now forces $x_i=a_iq_i^2$ in those positions by the factorization argument of the [quintic reduction](https://github.com/lefttosolve2/open-math-agents/pull/265550).

Fewer than $N$ blocks can satisfy the slow inequality by the family bound. On every other block the increase, multiplied by $N$, is at least $x_{2048N}$. Summing gives [the amplification estimate](SigmaSupercubicAll.lean#L165)

$$x_{4096N}\ge 256x_{2048N}.$$

## From dyadic intervals to all large indices

Take $D=8192^3 C$. For all sufficiently large $j$ with $x_j\le Cj^3$, set $N=\lfloor j/4096\rfloor$ and $b=2048N$. Then $b<j\le4b$ and $x_{4096N}\le DN^3$. The estimate gives $256x_b\le x_j$, hence $x_b\le Cb^3$.

Let $M$ be a common threshold for this argument. By [strong induction](SigmaSupercubicAll.lean#L244), $j^4\le M^4x_j$ whenever $x_j\le Cj^3$. For $j<M$ this follows from positivity. In the induction step use $j^4\le256b^4\le256M^4x_b\le M^4x_j$. Thus every positive index with $x_j\le Cj^3$ satisfies $j\le M^4 C$.
