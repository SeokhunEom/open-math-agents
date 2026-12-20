# Growth at every exponent below five

Write $x_j=(\sigma-1)^{[j]}(n)$ for iteration of the map $x\mapsto \sigma_1(x)-1$ starting at $n>1$. Assume that for every $i$ and every coprime factorization $x_i=ab$, the residue of $a$ modulo $12$ belongs to $\{0,1,4,9\}$. These are the hypotheses of [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2).

[**SigmaQuint.eventual**](SigmaQuintEventual.lean) proves that for any real $r<5$ and real $C$ there is a threshold $T$ such that every such orbit has a squarefree term or

$$
x_j>Cj^r\quad\text{for all }j\ge T.
$$

In particular $x_j/j^r$ tends to infinity for each $r<5$ in any counterexample. The threshold is independent of $n$. Its proof gives no numerical value. The exponent $5$ is excluded, and R2.H2 remains open.

## From a slow orbit to a prime chain


It is enough to show that for each integer $d\ge1$ all sufficiently late terms satisfy $x_N^d>N^{5d-1}$ unless a squarefree term occurs. [Doubling the denominator](SigmaQuintAmplify.lean) absorbs arbitrary constants, and [real powers](SigmaQuintReal.lean) give the stated exponents.

Suppose there are arbitrarily large exceptions. [Choose](SigmaQuintGrowth.lean) one orbit for each in a strictly increasing sequence of such $N$. Use the integral level

$$
L=\lfloor N^{5d/(5d+1)}\rfloor,\qquad
x_N\le L^5,\qquad L\le N\le L^2
$$

for large $N$ by [the root estimates](SigmaQuintScale.lean). Sample a position $p$ in $[N/4,N/2]$ by [an ultrafilter](SigmaGapsPopulation.lean) that avoids sets having $o(N)$ positions per level. Call an offset $m$ **short** when $m^k\le N$ holds along the ultrafilter for every fixed $k$. It may depend on the sample.

For any positive short $m$, label a position by $m$, $p\bmod m$ and $\lfloor\log_2 x_p\rfloor$. These labels fit [lists of subpower cardinality](SigmaHarvestSample.lean). The forward intervals for equal labels at a given level are disjoint. The same holds in the dyadic height band after normalizing that band to integer length $O(N)$. [Packing](SigmaHarvestCharge.lean) forces the normalized charge $\min(N,\lfloor N(x_{p+m}-x_p)/x_p\rfloor)$ to be short. This implies [the slow growth test](SigmaHarvestSubpower.lean) $L(x_{p+m}-x_p)<x_p$.


Apply this test with $m=j+3$ at every short offset $j$. [The resulting arrays](SigmaHarvestReturn.lean) are independent of the chosen horizon. Through position $j+1$ they have the form

$$
x_{p+i}=a_iq_i^2,\qquad
a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1),
$$

with distinct primes $a_i,q_i>L$, $a_i\equiv1\bmod 12$, $q_i\equiv2\bmod3$. To see why the fifth power appears, the slow growth test excludes every nontrivial divisor at most $L$. At most four prime factors with multiplicity can fit below $L^5$. The normal form and the parity of the next term leave exactly the indicated shape. See [the finite chain lemma](SigmaSupercubicAll.lean) and [canonical factorization](SigmaFreshCoordinates.lean). Strict increase gives a broad initial value. Any subpower list of labels permits a short return to a later position with the same label and on the same orbit.

## A basis chosen from the observations

Use the ultrafield and constant field $F$ of [the triangular argument](TRIANGULAR.md). Mark the cells at **all** short offsets, regarded as ordinary external indices for this construction. [Six generators](SigmaTriPropagation.lean) suffice to obtain a field $E$ with the starting value, closed under taking both factors and the next state from any marked state already in $E$.

The [box argument](SigmaBoxFinite.lean), extended to any fixed finite set of generators, gives finite-dimensional span over $F$ for all natural representatives at most $N^5$ in $E$. It uses simultaneous polynomial charts, a prime of good reduction, a lattice cover, and [preservation of linear independence](SigmaPinRank.lean) after adjoining a sufficiently short label. Choose [a basis](SigmaPinFrame.lean) from one and the actual coordinates of the captured states. Its span [contains the first pair and is closed under moving forward one step](SigmaQuintMove.lean).

## Why a moving horizon requires more

Ordinary induction gives each fixed position. The sampled offset may tend to infinity. To cover every short offset with the same instructions, use a [finite machine](SigmaForecastSetup.lean) to test linear coordinates and the cubic transition identity on the basis.

If the actual successor is $br^2$ and a trial pair gives $xy^2=br^2$ with denominators at most $K$, clearing denominators gives
$\lvert\mathrm{num}(y)\rvert\mid r\,\mathrm{den}(x)\mathrm{den}(y)$.
Since $r$ is prime, [either $y$ or $y/r$](SigmaPinFraction.lean) is a signed fraction with both parts at most $K^2$. Choose $K$ to be a small fixed root of $N$ using the rank stability of $E$. For elements of $E$, two such short labels [force membership in $F$](SigmaPinIsolation.lean).

The [direction test](SigmaPinScreen.lean) allows a row independent of the row for one, or a scalar multiple by a known integer above $L$. The actual root passes in either case. Since $K^2\le L$, both alternatives exclude the small branch for $y$. [Comparing rows](SigmaPinPredict.lean) leaves exactly the ambiguity $(b,r)\mapsto(b/t^2,tr)$ with $t$ a unit at every prime above $L$.

A pointwise comparison of choices still leaves a branching problem. [Determinant indices](SigmaIndexBoth.lean) control the prime factors of competing scalings. [Local tests](SigmaPadUniversal.lean) give a uniform guard at any fixed prime, and a [tree bound](SigmaTreeFinite.lean) controls the remaining paths. [SigmaDriver.run](SigmaDriverApply.lean) gives a single listed program for every short horizon. [SigmaPin.Frame.program](SigmaPinDriver.lean) checks its hypotheses for these chains.


Finally the program plus the [locations of the basis observations](SigmaPinSeed.lean) is a label. A short positive return with equal label acts by a [single matrix](SigmaPinPattern.lean) on all the coefficient pairs. The resulting bounded-order recurrence across all phases [contradicts the finite chain bound](SigmaPinExclude.lean) as in [the stride argument](STRIDE.md). This proves [exclusion](SigmaPinIsolation.lean) and hence [the growth estimate](SigmaHarvestReduction.lean).

## Reproduction

Use the [replay instructions](README.md#reproduction), appending `--target SigmaQuintEventual` for the target and its dependencies. See the [verification record](checks/replay-quintic.log). The full set uses Lean 4.34.1, Mathlib at `d13f23b` and 916 OpenAI Math modules at `0a7d702`. This is a supplementary proof and uses a different import set from the Left to Solve checker.
