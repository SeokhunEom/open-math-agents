# A test on the primes after three marked rows

Fix nonnegative integers $m,n$ and $h\ge32$. For sufficiently large $N$, let $\mathcal D$ be any set of at most $N^{1/(12h)}$ nonzero integer plane equations with degree less than $n$ in each variable. There is a [single list](SigmaShapeBoundsAll.lean#L466) $E\subset\mathbb Z^2$ with
$$
|E|^{6h}\le N^{6h-1}
$$
that works for **all** the prime segments described below. Neither the positions of the segments nor a bound on the coefficients of the equations is required in advance.

Consider $m+7$ consecutive transitions, indexed locally from zero. The rows have primes $q_i,a_i>N$ and satisfy
$$
X_i=a_i q_i^2\le N^5,\qquad X_{i+1}+1=(a_i+1)(q_i^2+q_i+1).
$$
Assume $q_1,q_2\equiv2\bmod3$ and $a_i\equiv1\bmod4$ for $0\le i<m+7$. At each of the first three rows $(q_i,a_i)$ at least one equation in $\mathcal D$ vanishes. The three equations may differ. No equation is imposed at later rows.

If none of the three signed differences
$$
(q_{i+1}-q_i,a_{i+1}-a_i),\qquad 0\le i\le2
$$
is in $E$, one of the following two alternatives holds on the **whole interval** $3\le i\le m+3$.

* [Degree four](SigmaShapeBoundsAll.lean#L392). Every $a_i>N^{2-4/h}$, every $X_i>N^{4-8/h}$, and $q_i\equiv q_3\bmod4$ throughout.
* [Degree five](SigmaShapeBoundsAll.lean#L395). Every $X_i>N^{5-8/h}$. At each position $a_i>N^{3-4/h}$ or $q_i>N^{2-4/h}$. In every adjacent pair at least one position satisfies both $a_i>N^{3-4/h}$ and $q_i<N^{1+2/h}$.

In particular the list must be hit in the first three steps if [some inner state](SigmaShapeBoundsAll.lean#L567) is at most $N^{4-8/h}$. It must also be hit when [the residues change](SigmaShapeBoundsAll.lean#L575) in the inner interval and some inner state is at most $N^{5-8/h}$. The size and residue tests may be witnessed at different positions.

## Proof

Use the [rigid paths theorem](RIGIDPATHS.md) with $K=m+5$. Before accounting for the size tests there are at most $N^{47/48}$ exceptional starting pairs and at most $N^{1/(3h)}$ paths. A path starts at some $i\in\{0,1,2\}$ and its coordinates are polynomials in the same initial minimum $t\le N^2$.

For each coordinate polynomial $P$ of degree $1\le d\le3$ discard inputs giving natural values $P(t)\le N^{d-4/h}$. The [integer sample estimate](LATTICE.md) bounds their number $s$ by
$$
s^{dh}\le N\lfloor N^{d-4/h}\rfloor^h\le N^{dh-3},\qquad s^h\le N^{h-1}.
$$
One discarded input on one path determines the initial pair. [Take the union](SigmaShapeBoundsAll.lean#L218) over both coordinates, the $K+1$ rows and all paths. The new pairs number at most $N^{1-1/(3h)}$ for sufficiently large $N$. Combining with the old list gives the claimed exponent. Each exceptional pair determines its successor uniquely by the prime-square factorization, so passing to signed differences does not increase the size.

Every possible start covers the [same middle interval](SigmaShapeBoundsAll.lean#L404) at internal positions $1,\ldots,K-2$. In degree four the cofactor is quadratic and the [dyadic restriction](SigmaDyadicAll.lean#L494) applies. In degree five the degree pairs are $(1,3)$ or $(2,1)$ and two of the latter cannot be adjacent. The state cap implies the upper bound on the base wherever the cofactor exceeds $N^{3-4/h}$. These facts give the two tests.

## Relation to the open problem

The [sufficient condition](SigmaShapeBoundsAll.lean#L505) asks for fixed parameters so that every long enough prime chain in the quintic problem has such a marked segment violating both alternatives. [Given this condition](SigmaShapeBoundsAll.lean#L514), take the list above and the exponent $6h-1$ in H2 of [the quintic reduction](https://github.com/lefttosolve2/open-math-agents/pull/265550). The condition itself remains open.

## Reproduction

The [source](SigmaShapeBoundsAll.lean) uses the earlier proof modules and the OpenAI Vojta library. See [20 axiom reports](checks/SigmaShapeBoundsAll.axioms.txt), the [full replay on Lean 4.34.1](checks/replay-shapebounds.log) and [reproduction instructions](README.md#reproduction).
