# Moving curves and two prime transitions

Consider the chains from the [quintic reduction](https://github.com/lefttosolve2/open-math-agents/pull/265550). They have
$$
X_i=a_iq_i^2\le N^5,\qquad X_{i+1}+1=(a_i+1)(q_i^2+q_i+1)
$$
with distinct primes $q_i,a_i>N$, $a_i\equiv1\bmod 12$, $q_i\equiv2\bmod 3$. Take a fixed positive integer $n$. For every sufficiently large $N$ choose any list $\mathcal C$ of nonzero integer polynomials of [degree less than $n$ in each variable](SigmaSlabAll.lean#L304), with $|\mathcal C|^{50}\le N$. The list and coefficients may vary with $N$.

A **visit** has at least two transitions left and $P(q_i,a_i)=0$ for some $P\in\mathcal C$. All lists below work for all visits in all chains, with no restriction on length.

## When both primes are at most the five-thirds power

* For a single equation the number of [distinct pairs](SigmaSlabAll.lean#L374) is at most $N^{24/25}$ in this region.
* Across the whole list there are [at most $N^{49/50}$ distinct pairs](SigmaSlabAll.lean#L440) and [at most that many differences](SigmaSlabAll.lean#L487) $(q_{i+1}-q_i,a_{i+1}-a_i)$. In particular this applies if [$X_i^3\le N^{11}$](SigmaSlabAll.lean#L526). Both later states may use the full quintic box.
* If for some fixed length every chain has a visit in this region for a suitable common list at each large scale, [the first hypothesis](SigmaSlabAll.lean#L547) of [PR 288062](https://github.com/lefttosolve2/open-math-agents/pull/288062) follows. This uses the [equivalence with hitting exact pairs](SigmaSieveAll.lean#L1666).

## The entire quintic range

The [pair theorem](SigmaSlabAll.lean#L935) and the [signed difference theorem](SigmaSlabAll.lean#L984) each give at most $N^{99/100}$ exceptions. Every visit outside the respective list has $\max(q_i,a_i)^3>N^5$ and one of the following descriptions.

| Smaller prime | Possibilities |
| --- | --- |
| $q_i$ | $q_i\in V$ or $a_i=F(q_i)$ with $F$ quadratic or cubic |
| $a_i$ | $a_i\in W$ or $q_i=G(a_i)$ with $G$ quadratic |

The two sets of smaller primes and the two collections of rational polynomials each have size at most $n|\mathcal C|$. The degrees in the table are exact. Constant and affine graphs have been included in the exceptional lists.

## Proof

Use $B=\lfloor N^{1/24}\rfloor$, so $B^{24}\le N\le B^{25}$ at sufficiently large scales. From two transitions a [moving oblique line](SKEW.md) contributes at most $N^{5/6}\le B^{21}$ pairs. On any axis-parallel line with the varying coordinate at most $B^{42}$, use the [one-step sieve](SIEVE.md) with exponent 25 on intervals of length $N$. Each interval contributes at most $B$ pairs. This gives [at most $B^{20}$ pairs](SigmaSlabAll.lean#L62) altogether.

Apply the [moving curve theorem](MOVING.md) to one equation. In the first region the only graphs are constant or affine. The total cost, including the $B^{23}$ exceptions from the determinant, is at most $2B^{23}$. Raising to power 25 absorbs the factor two for large $B$. In the full box sort the primes first. Since $\min(q_i,a_i)^3\le N^5$, the first coordinate still fits the width $B^{42}$. The second fits $B^{75}$ or $B^{50}$ according to orientation. The [sector estimate](SigmaSlabAll.lean#L766) discards all constant and affine graphs at the same cost, leaving vertical lines and the graphs in the table.

Take the union over the equations. Each of the two sector lists and the balanced list has size at most $N^{49/50}$. Their union has size at most $N^{99/100}$ for large $N$. Prime factorization determines the next pair from the current one, so the same count applies to differences.

It remains to show the necessary concentration or obtain a count by other means. In the larger range the listed nonlinear and vertical possibilities also require further analysis.

## Verification

Follow the [full replay instructions](README.md#reproduction) with Lean 4.34.1. [SigmaSlabAll](SigmaSlabAll.lean) imports both SigmaMovingAll and SigmaSkewAll. To share the same definitions, SigmaSkewAll now imports SigmaArcAll in place of SigmaFlatAll. The previous lemmas are present in both files. This is the only change to SigmaSkewAll and its 56 axiom reports agree with the earlier version. See the [42 new axiom reports](checks/SigmaSlabAll.axioms.txt) and the [combined kernel replay](checks/replay-slab.log).
