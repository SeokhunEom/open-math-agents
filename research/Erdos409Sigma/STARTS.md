# Counting every starting pair in six transitions

At level $N$, suppose $q_i,a_i$ are distinct primes above $N$ with $q_i\equiv 2\bmod 3$ and $a_i\equiv 1\bmod 12$. Write $X_i=a_iq_i^2$. For $0\le i\le 6$ assume $X_i\le N^5$ and for $0\le i<6$ assume

$$X_{i+1}+1=(a_i+1)(q_i^2+q_i+1).$$

[**SigmaPowerStarts.starts**](SigmaPowerStarts.lean) gives positive integers $e,k$ and a threshold $M$. At every $N\ge M$ there is one set $U_N$ with

$$|U_N|^{k+1}\le N^k$$

containing **every** $(q_0,a_0)$ for which such a chain exists with $X_0^e\le N^{3e+1}$. These constants are existential. There is no distinctness assumption between different chains. In particular the result allows different starting values to lead to the same state before the sixth transition.

[**SigmaPowerStarts.differences**](SigmaPowerDifferences.lean) gives the same estimate on one set containing all first signed differences $(q_1-q_0,a_1-a_0)$. The first state determines the next one. An equality $a q^2=b r^2$ among prime coordinates forces $q=r$ by divisibility by $q^2$, and then $a=b$.

## Level rescaling and inverse counts

The [six-transition estimate](POWER.md) gives $d>0$ such that for all large $m$, if $b^d\le m$ and $b\ge1$, a family at level $m$ has size strictly less than $m$ provided the first six pairs have both primes at most $bm$, and distinct members have different pairs in each of the first five columns.

1. [Lower the level](SigmaPowerLower.lean) to the least $m$ satisfying $m^{10d+1}>N^{10d}$. Thus $m\le N$, and $s<m$ implies $s^{10d+1}\le N^{10d}$. Any $X^{10d}\le N^{30d+1}$ satisfies $X^{2d}\le m^{6d+1}$. At this new level there is a single $b$ as above with $X\le bm^3$ throughout the range.
2. Set $e=20d$. In one transition $X_{i+1}\le6X_i$. Thus $X_0^e\le N^{3e+1}$ ensures $X_i^{10d}\le N^{30d+1}$ through position six for large enough $N$. The [column argument](SigmaPowerColumn.lean) chooses one chain for each fourth state $X_4$. Equality in any earlier column would propagate to that state. Both primes in each pair exceed $m$, so $X_i\le bm^3$ gives the two coordinate bounds. Consequently there are at most $N^{10d/(10d+1)}$ fourth states.
3. [Enumerate predecessors](SigmaPowerBack.lean). For $X_{i+1}=y$ every preceding pair is among

$$
\left(\left\lfloor\sqrt{(y+1)/c-1}\right\rfloor,c-1\right),\qquad c\mid y+1.
$$

Indeed $c=a_i+1$ makes the radicand $q_i^2+q_i$. The divisor estimate applied to $y+1\le N^6$ gives a uniform subpower number of candidates. At each of the four backwards steps replace the current parameter $j$ in $S^{j+1}\le N^j$ by $2j+1$. Starting at $10d$ gives $k=160d+15$.

## Relation to the open step

[**SigmaPowerStarts.packing**](SigmaPowerPacking.lean) checks the first hypothesis of the reduction of [R2.H2.R3.H2.R2.H1](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R2.H1) to endpoint counts. It gives fewer than $N$ possible fourth states in the low range even with the extra cap $X_i\le N^5$ omitted. The bound follows from the first height and the fixed length. The Lean declaration of H1 in this file is the same as the first hypothesis in the reduction.

The higher range, where $X_0^e>N^{3e+1}$, remains open. The [replay](README.md#reproduction) uses Lean 4.34.1 and the relative Jacobian results. The submitted reduction itself uses the official Lean 4.33.1 environment and treats both hypotheses as assumptions.
