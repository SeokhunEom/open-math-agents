# Growth below thirteen quarters

Let $x_0=n>1$ and $x_{i+1}=\sigma(x_i)-1$. Suppose every unitary divisor of every $x_i$ is congruent to $0,1,4$ or $9$ modulo 12. Suppose no $x_i$ is squarefree. These are exactly the hypotheses of a counterexample to [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2).

[**SigmaProductGrowth.eventual**](SigmaProductGrowthEventual.lean) proves that for every choice of nonnegative integers $d,e,C$ with $4d<e$, there is a threshold $J$ independent of the starting value such that
$$
Cj^{3e+d}<x_j^e\quad(j\ge J).
$$
Thus $x_j/j^\gamma$ tends to infinity for every $\gamma<13/4$. For example $x_j^5>Cj^{16}$ eventually for every fixed $C$. The bound leaves open the existence of faster growing orbits. Neither a bound at the endpoint nor termination is claimed.

## A product bound in finite chains

[**SigmaSeries.hitting**](SigmaSeriesHitting.lean) holds for the same $d,e$. There are positive integers $C,k$ and a set $V_N$ of at most $N^{k/(k+1)}$ states for every sufficiently large $N$. Put $M\ge C(1+\lfloor\log_2(N^5)\rfloor)$ and $L=4M+4$. Consider any sequence of pairs $a_i,q_i$ for $0\le i\le L$ such that

* $a_i,q_i$ are distinct primes greater than $N$, with $a_i\equiv 1\bmod 12$ and $q_i\equiv2\bmod 3$,
* $X_i=a_iq_i^2\le N^5$ and $(a_iq_i)^e\le N^{2e+d}$,
* $X_{i+1}+1=(a_i+1)(q_i^2+q_i+1)$ for $i<L$.

Some $X_i$ lies in $V_N$. This allows imbalanced pairs. Either prime individually may be larger than $N^{10/9}$. In particular the product inequality holds when $X_i^e\le N^{3e+d}$, since $q_i>N$. The [slow-block argument](SigmaProductGrowthHit.lean), [descent](SigmaProductGrowthDescent.lean) and [orbit bound](SigmaProductGrowthOrbit.lean) then work as in [GROWTH](GROWTH.md). The small increase from $d/e$ to $(9d+2)/(9e)$ absorbs the logarithm and any fixed multiplier.

## Why matching two intervals still implies a recurrence

The [two-sided word](SigmaWideTrack.lean) in the ultrafilter argument has broad states at every offset. Write $F$ for the [bounded-height table field](TABLES.md) and $K$ for the full table field. There are three main changes to the recurrence proof in [DYNAMICS](DYNAMICS.md).

1. **Finite rank and finite types.** A [common polynomial in six coordinates](SigmaRankAll.lean) gives [finite linear rank over $F$](SigmaWideRank.lean). A [constant list](CONSTANT.md) of state equations lifts to [finitely many surfaces](SigmaWideSurfaces.lean) over $K$ on triples $(a_i,q_i,q_{i+1})$. Each initial pair is algebraically independent over $K$. Send it to the two formal variables in a fixed algebraic closure of $K(A,Q)$. [Each next pair](SigmaEncodingLevels.lean) has only finitely many possible images because the specialized polynomial is nonzero and the new cofactor is determined by the new base. This yields [finitely many matching types](SigmaEncodingTypes.lean) for every fixed length.
2. **A common field of scales.** In the differential equation for three bases, the [scale](SigmaBandScale.lean) $S_i$ can now vary. Its [height](SigmaBandHeight.lean) is at most $\delta\log N$ for any fixed $d/e<\delta<1/4$. The [Jacobian inequality](SigmaBandPrice.lean) forces any two such scales to be [algebraically dependent](SigmaBandCurve.lean). At a place given by a new prime, [cancel all common powers](SigmaLocalizationNormalize.lean) of that prime in rational functions of the coordinates. This proves stability under the incoming tangent. A nonconstant scale is [transverse](SigmaBandIncoming.lean) there. Consequently every nonzero element algebraic over $F(S_i)$ is a unit in each of the chosen local rings when $S_i$ is nonconstant.
3. **Exact propagation.** A matching preserves the span of coordinates on a selected interval. By [unique factorization](SigmaTableFactorRigidity.lean), once a pair matches, the next base has image $t$ times its target, $t\in F^\times$. Comparison of flows transports one scale up to a constant. Either a nonconstant scale has matched, controlling all subsequent scale inverses, or an initial constant stretch [propagates](SigmaExtendedReady.lean). Both cases imply that the following base has image divisible by its target in the corresponding local ring. [The discrepancy identity](SigmaExtendedExtend.lean) now forces $t=1$. The resulting [common recurrence](SigmaExtendedRecurrence.lean) and its continuation apply to [the full track](SigmaWideStructured.lean).

See [reproduction instructions](README.md) and the [kernel replay log](checks/replay-wide.log).
