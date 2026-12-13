# Arbitrary integer polynomials in the square base

Put $\Phi(x)=x^2+x+1$. An edge has the form

$$
aq^2\longrightarrow br^2,\qquad br^2+1=(a+1)\Phi(q).
$$

All four variables are primes greater than $N$, and both states are at most $N^5$. The following estimates require no congruences. The two primes in a state can even coincide. Fix any positive integer $h$. All thresholds below depend only on $h$.

## Bounds

* For $M\ge N\ge 2$ with $M$ sufficiently large, choose **any** $P\in\mathbb Z[X]$. In an interval $[t,t+M]$ there are [at most $M^{1/h}$ inputs](SigmaPolyGraphAll.lean#L1013) $q$ on edges with $a=P(q)$ and $r>M$. The degree and the coefficients may grow without bound.
* For $N$ sufficiently large and $B=\lfloor N^{1/(8h)}\rfloor$, each polynomial has [one list of at most $N^{1/h}$ exact pairs](SigmaPolyGraphAll.lean#L1158) covering all such edges with $a=P(q)$ and $q\le B^2r$. Here $q$ is unrestricted within the original box and only $r>N$ is required.
* For a finite set $\mathcal V$ of polynomials, suppose $a_i=P_i(q_i)$ for every input to $16h$ transitions, where $P_i\in\mathcal V$. There are [at most $|\mathcal V|N^{1/h}$ starting pairs](SigmaPolyGraphAll.lean#L1234). Each polynomial has its own list independent of the family, and the choices can change freely at every step. A [prescribed sequence](SigmaPolyGraphAll.lean#L1254) over $32h$ transitions allows at most $N^{1/h}$ starting pairs. No polynomial is prescribed at the terminal position.

## Why the full square lies on one irreducible factor

Set $F=(P+1)\Phi-1$. For any factorization $F=GH$ in $\mathbb Z[X]$, reduce $G,H$ modulo $\Phi$ to $xX+y,uX+v$. Their product is $-1$ in the quotient. Thus

$$(x^2-xy+y^2)(u^2-uv+v^2)=1.$$

Both factors are nonnegative integers. The [norm-one solutions](SigmaPolyGraphAll.lean#L88) give remainders $\pm1,\pm X,\pm(X+1)$. At $q$, a nonzero multiple of $\Phi(q)$ plus such a remainder has absolute value at least $q^2$. Since $r\le N^2<q^2$, having $|G(q)|=r$ would force $r=q$ or $r=q+1$. The latter contradicts oddness. In the former case, reduction modulo $q$ forces $a=q$, after which $q^2\mid 2q$ is impossible. This [excludes the value $r$](SigmaPolyGraphAll.lean#L162) up to sign.

If $r$ divides both $G(q)$ and $H(q)$, then the product of their absolute values divided by $r^2$ is the prime $b$. One factor would have absolute value $r$. Consequently whenever $r\mid G(q)$, [we have $r^2\mid G(q)$](SigmaPolyGraphAll.lean#L218). Choose an irreducible such factor. All irreducible factors have positive degree by the same unit argument, and a [list of at most $\deg F$ factors](SigmaPolyGraphAll.lean#L841) suffices for all inputs.

## Removing coefficient and degree bounds

First assume $\deg P\le d$, and put $D=d+2$. For any chosen irreducible factor $G$, either there are at most $D$ inputs of interest or there are $D+1$ distinct integer inputs $q\le M^2$ with $|G(q)|\le M^5$. [Newton interpolation](SigmaPolyGraphAll.lean#L749) in the second case bounds all coefficients by $M^{5+5D}$. At each division by $X-q_0$ the other values increase in absolute magnitude by a factor of at most two. Reconstructing a polynomial from its quotient and sample value costs a factor of at most $M^4$ in the coefficient bound.

The polynomials $G,G'$ have no common factor of positive degree. For a pair $U,V$ in descending degree order, replace $U$ by

$$\operatorname{lc}(V)U-\operatorname{lc}(U)X^{\deg U-\deg V}V.$$

This preserves simultaneous roots modulo a prime, introduces no common factor of positive degree, and increases a coefficient bound $H\ge2$ to at most $H^3$. [Iteration](SigmaPolyGraphAll.lean#L434) gives a nonzero integer of magnitude $M^{O_D(1)}$ divisible by every prime at every simultaneous root. Only $O_D(1)$ such primes exceed $M$. The reduction of $G$ modulo any prime is nonzero since otherwise $\Phi$ would divide $1$ there. Each prime therefore accounts for [at most $D$ inputs](SigmaPolyGraphAll.lean#L533) in the interval. For all other marked inputs apply the [polynomial sieve](SIEVE.md) to $G$, encoding each signed coefficient by two positive parameters. Summing with room in the exponent gives the [bounded-degree estimate](SigmaPolyGraphAll.lean#L943).

Finally let $K=\lfloor M^{1/(4h)}\rfloor$ and $d=24h$. At all samples $|P(q)|\le M^3<K^d$ for large $M$. Anchor at the least remaining input $q_0$, and replace $P$ by

$$\frac{P(X)-P(q_0)}{X-q_0}\in\mathbb Z[X].$$

Discard inputs in $[q_0,q_0+2K)$. The new values have absolute value less than $K^{d-1}$. [Repeat](SigmaPolyGraphAll.lean#L780) until the remaining values are zero. Reversing the steps gives a polynomial of degree at most $d$ agreeing with the original one outside at most $2dK$ discarded inputs. The bounded-degree estimate with exponent parameter $2h$ now proves the first bound.

## From windows to a single cofactor

Use scales $M=NB^j$ for $0\le j<16h$ and $M<r\le BM$. If $q\le B^2r$ then $q\le B^3M$. The window estimate with parameter $16h$ gives at most $B^2$ inputs per interval of length $M$ since $M\le N^2\le B^{32h}$. [Union over the intervals and scales](SigmaPolyGraphAll.lean#L1127). At least one edge among $8h$ successive transitions [must satisfy](SigmaPolyGraphAll.lean#L1195) $q_i\le B^2q_{i+1}$, for otherwise $q_0>B^{16h}q_{8h}>N^2$. To count all starting pairs use $2h$ and the [fixed-depth predecessor estimate](SigmaDriftAll.lean#L938).

Restore the admissibility conditions of [PR 288062](https://github.com/lefttosolve2/open-math-agents/pull/288062). Call a common list small if for some fixed $d\ge0$ its size raised to $d+1$ is at most $N^d$. In each of the following statements one length $L>0$ and exponent parameter $d$ must work at every sufficiently large scale. H1 in the PR is equivalent to each statement.

1. There is a small list containing [all first cofactors $a_0$](SigmaPolyGraphAll.lean#L1353) of admissible chains of length $L$.
2. A small family of [integer polynomial graphs](SigmaPolyGraphAll.lean#L1338) covers all starting pairs.
3. For any prescribed sequence $P_N\in\mathbb Z[X]$, a small list contains all [first signed errors](SigmaPolyGraphAll.lean#L1386) $a_0-P_N(q_0)$.
4. For each chain [one hit](SigmaPolyGraphAll.lean#L1412) by a small common graph family suffices, at an input with $q_i\le\lfloor N^{1/(16(d+1))}\rfloor^2 q_{i+1}$.

For necessity project the [list of all starts](SigmaDriftAll.lean#L978). Constants are polynomials, and errors correspond to vertical translations. For sufficiency apply the starting graph condition to consecutive tails, and the family estimate with $h=2(d+1)$. The list of all starts then has size at most $N^{(2d+1)/(2d+2)}$. For the last statement use the individual lists at a hit and the same union estimate. These equivalences leave the existence of a small list open.

## Verification

[Reproduction](README.md#reproduction) uses Lean 4.34.1. See the [60 axiom reports](checks/SigmaPolyGraphAll.axioms.txt) and the [kernel log](checks/replay-polygraph.log). The catalog submission remains independent of this supplementary code.
