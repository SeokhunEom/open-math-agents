# Large cofactor products in every long interval

Fix integers $0\le d<e$. Put $H=1+\lfloor\log_2(N^5)\rfloor$. Suppose $x_0=n>1$ and $x_{i+1}=\sigma(x_i)-1$. Assume every unitary divisor of every iterate has residue $0,1,4$ or $9$ modulo $12$, and no term is squarefree.

[**SigmaCrossGrowth.many**](SigmaCrossGrowthOrbit.lean) gives a positive integer $K$ depending only on $d,e$. For every sufficiently large $N$ and every $b\ge0$ with $x_{b+KNH^2}\le N^5$, more than $N$ distinct indices $j\in[b,b+KNH^2)$ satisfy
$$
x_j=a q^2,\qquad x_{j+1}=a' r^2,\qquad (aa')^e>N^{2(e+d)}.
$$
Here $a,q,a',r$ are primes greater than $N$, distinct within each pair, with $a,a'\equiv1\bmod12$ and $q,r\equiv2\bmod3$. The [definition](SigmaCrossGrowthHeavy.lean) includes all these conditions. The choice $d=e-1$ gives $aa'>N^{4-2/e}$. At that choice, if the endpoint satisfies $x_{b+KNH^2}^e\le N^{4e+t}$ for $0\le t\le e$, the [same visits](SigmaCrossGrowthTight.lean) also satisfy
$$
(qr)^e<N^{2e+t+1}.
$$
Indeed $N^{e+d}(qr)^e<x_{j+1}^e$ by [multiplying the two states](SigmaCrossGrowthPair.lean).

## A finite hitting theorem

[**SigmaCrossSeries.hitting**](SigmaCrossHitting.lean) gives positive integers $C,k$ and a single set $V_N$ with $|V_N|^{k+1}\le N^k$ for each sufficiently large $N$. Take $m\ge CH$ and a [prime chain](SigmaCrossCenter.lean) of $4m+4$ transitions with $X_i=a_iq_i^2\le N^5$ and $X_{i+1}+1=(a_i+1)(q_i^2+q_i+1)$, with the prime conditions above. If
$$
(a_i a_{i+1})^e\le N^{2(e+d)}
$$
at every edge, then $X_i\in V_N$ for some position. No individual upper bound on a prime beyond that implied by these conditions is assumed.

Write $a,q,a',r$ for two consecutive pairs. Since $aq^2\le a'r^2$,
$$
(aq)^e\le N^{e+d}r^e,\qquad a^e,q^e\le N^{e-1}r^e.
$$
These [estimates](SigmaCrossCost.lean) give a positive margin for the Jacobian bound and control visits to plane curves. For the latter we may multiply $d,e$ by $24$.

1. The [single-visit reduction](RIGIDPATHS.md) gives three possibilities for a short list of bounded-degree equations. The initial pair is exceptional, the smaller prime is on a short list, or a polynomial path gives the prime pairs.
2. In the second case, [partition](SigmaCrossStrips.lean) $N<r\le N^2$ into at most $4e$ intervals $M<r\le MB$ with $B=\lfloor N^{1/(2e)}\rfloor$. The [free input coordinate](SigmaCrossRange.lean) $x$ has $x/M\le N^{1-1/(2e)}$. Each interval of width $M$ for $x$ costs at most $M^{1/(16e)}$ possibilities by the [short-interval sieve](SigmaSieveAll.lean). Summing over [both orientations](SigmaCrossPartnerList.lean) still gives a power saving.
3. In a path of state degree four both initial cofactor charts are quadratic and at least one of the first two cofactors satisfies $a_i^e\le N^{2e-1}$. In state degree five one of those charts is cubic and $a_i^e\le N^{3e-1}$. The [choice of chart](SigmaCrossChoice.lean) and the [count of integral values](SigmaCrossGraphCount.lean) give a power-saving list of pairs at position zero or one.
4. These [lists](SigmaCrossLists.lean) give [algebraic independence](SigmaCrossIndependent.lean) on every broad sample. This supplies the [finite-dimensional space](SigmaCrossRank.lean), [matching criterion](SigmaCrossCheck.lean) and [recurrence](SigmaCrossRecurrence.lean) as in [FOUR](FOUR.md).

## Passing to the orbit

Use blocks of $4CH+6$ transitions. There are $H$ consecutive groups of $512N$ blocks in the stated interval for $K=512(4C+6)$. One [group](SigmaCrossGrowthStretch.lean) has final state less than $256$ times its initial state. At least $2N$ blocks in that group have gain less than the initial state divided by $2N$. Each such block supplies either a state in $V_N$ or a large cofactor product. Strict growth allows fewer than $N$ blocks of the first kind, leaving [more than $N$ distinct visits](SigmaCrossGrowthMany.lean).

The argument leaves open whether such visits can be ruled out or a fast orbit can be excluded. The argument does not settle [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2).

See the [reproduction instructions](README.md) and the [kernel replay log](checks/replay-quintic.log).
