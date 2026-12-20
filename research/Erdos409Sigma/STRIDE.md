# Growth above four

Write $x_0=n>1$ and $x_{i+1}=\sigma(x_i)-1$. Suppose each unitary divisor of every $x_i$ has residue in $\{0,1,4,9\}$ modulo twelve.

[**SigmaFresh.eventual**](SigmaFreshEventual.lean) proves that there is a **fixed** positive integer $D$ such that for every nonnegative integer $C$ there is $T$ with the following property. For every starting value as above, either an iterate is squarefree or
$$
C j^{4D+1} < x_j^D \qquad(j\ge T).
$$

Thus for a counterexample to [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) the ratio $x_j/j^{4+1/D}$ tends to infinity. [The subsequence criterion](SigmaFreshSubsequence.lean) states the consequence for a proposed upper bound. The argument does not give a numerical $D$ or exclude faster orbits.

## Sampling a moving window

Suppose no uniform exponent above four works. [Choose](SigmaFreshGrowth.lean) increasing lengths $N$ and orbits with $x_N\le N^{4+o(1)}$. [Sample](SigmaGapsPopulation.lean) a position $p$ in $[N/4,N/2]$ using an ultrafilter which excludes every set with $o(N)$ positions per level. Write **short** for a quantity $b$ satisfying $b^k\le N$ eventually along this ultrafilter for every fixed $k$. Its value can depend on the sample. A listed label can be put on lists of size at most $N^{1/k}$ for each $k$, with success on a set in the ultrafilter that may depend on $k$.

* For each label place disjoint integer intervals with left endpoints between zero and $O(N)$. [Packing](SigmaGapsBound.lean) shows the sampled length is short. Apply this to the [gap until the next occurrence](SigmaGapsRecurrence.lean) of a given listed label among positions satisfying a given successful predicate. The later occurrence is still in the same row.
* Choose the block from $p-2M$ to $p+6M+10$, with $M$ short and [as large as needed](SigmaFreshHorizon.lean) for a prescribed short horizon, the quartic lists, and every fixed logarithmic multiple. Label by $M$, starting residue modulo block length, and dyadic size of the initial state $X$. For each label the blocks are disjoint. With $Y$ the last state, the intervals based at $\lfloor NX/2^{\lfloor\log_2 X\rfloor}\rfloor$ of length $b=\min(N,\lfloor N(Y-X)/X\rfloor)$ are [disjoint too](SigmaGapsCharge.lean). Hence $b$ is short.
* Put $J=\lfloor N/(b+1)\rfloor$. The [relative gain](SigmaFreshLocal.lean) obeys $J(Y-X)<X$. Also $N^k\le J^{k+1}$ for every fixed $k$, eventually. The [short chain lemma](SigmaSupercubicAll.lean) supplies the prime coordinates at level $J$ through the first $8M+8$ transitions. By strict growth and [injectivity given a listed label](SigmaGapsWide.lean), the states avoid every power-saving list at $J$ simultaneously throughout that window. This gives the [series](SigmaFreshSeries.lean) of REWIND.

## Matching two positions

The [tables and bounded table constants](SigmaRangeLevels.lean) coincide at the two levels. For **every** short offset we can now take a window covering it. This family of windows allows a strengthening of [FORECAST](FORECAST.md). In particular the finite span now uses the unit and the reachable coordinates at all short offsets.

To obtain [one precision](SigmaRangeUniform.lean), assume there is a bad rescaling at each precision. A [single short horizon](SigmaRangeCountable.lean) dominates this countable collection of offending offsets. In its common window the [enlarged box test implies the local test](SigmaRangeNarrow.lean). The simultaneous rigidity argument at the local level rules out the rescalings. Consequently the [same program](SigmaRangeProgram.lean) works at every short horizon. A first failure would itself be short unless the program [succeeds up to a fixed positive power](SigmaRepeatInterval.lean).

Use the program and its basis offsets as a single colour. Select a later successful position of the same colour at a short positive distance $h$. Its [basis entries](SigmaRepeatPair.lean) are the evaluations of a listed rational matrix $C$ on the original basis. [Independence](SigmaRepeatIdentify.lean) gives $D_{j+h}=D_j C$ on the coefficient rows up to every short horizon. See [SigmaRepeat.pattern](SigmaRepeatProgram.lean).

## Interlacing the phases

A [dependence](SigmaStrideProject.lean) among the first iterates of the matrix gives a common bounded-order recurrence for all subsequences of stride $h$. Let its order be $r$. Apply the [quasipolynomial theorem](SigmaRecurrenceQuasiPolynomial.lean) in each phase. [Interlacing](SigmaStridePhases.lean) yields a polynomial table of period $h$ times the fixed period for $r$. With enough entries this gives the forbidden [translated prime cycle](SigmaStrideCycle.lean). The [length required](SigmaStrideCeiling.lean) is polynomial in $h$ and the logarithm of the box, for fixed $r$. It is therefore short. This [contradiction](SigmaExcludeImpossible.lean) applies to the [sampled family](SigmaFreshAlbum.lean), proving the uniform growth gap.

See [reproduction](README.md) and the [kernel replay log](checks/replay-quintic.log).
