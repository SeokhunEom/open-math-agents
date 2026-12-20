# Controlling predictions without a coefficient bound

[**SigmaMast.switching**](SigmaMastPaper.lean#L1285) strengthens the [moving-rule theorem](MOVING.md) for the prime chains arising in [Erdős 409](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination). It removes the bound on coefficient sizes and allows arbitrarily many additional denominator primes.

Fix natural numbers $d,r,j,k$ and a positive integer $\ell$. Suppose $a_i,q_i$ are primes in $(M,M^d]$ for $0\le i\le L$, with $q_i=2$ modulo $3$ and
$$
 a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1)
 \qquad (0\le i<L).
$$
Choose $j$ pairs of rational affine forms on $2r$ inputs. Assume the following [conditions](SigmaMastPaper.lean#L1192).

* For each $i$ with $i+r\le L$, some pair sends the frame $(a_i,q_i,\ldots,a_{i+r-1},q_{i+r-1})$ to $(a_{i+r},q_{i+r})$. The choice may change at every step.
* Choose a list of $k$ primes at most $M$, with repetitions allowed. Every coefficient of every form, including the constant term, is [integral](SigmaMastPaper.lean#L915) at every prime $p$ outside that list with $p^\ell<M$.

Then $L\le B(d,r,j,k,\ell)$. The list and all the coefficients may be chosen after seeing the chain. In particular, when every denominator prime is at least $M^{1/\ell}$, one may use $k=0$.

This gives a uniform bound for a class of chains. The existence of such descriptions on long enough pieces of general chains, and the termination question, remain open.

## Two simultaneous estimates

Take $K=\mathbb Q^{\mathbb N}/v$, with $M\to\infty$ along $v$. Consider an array $F_i(n)$ in $K$ whose rows lie in a finite-dimensional $K$-space of functions of $n$. Suppose each fixed row is integral and bounded by $O(M^d)$ on a set in another ultrafilter $u$. The integral elements here are germs of ordinary integers. The set in $u$ may depend on $i$.

Choose a basis of row germs along $u$ from the rows themselves. The expansion in that basis holds for every row on [one set](SigmaMastPaper.lean#L49) in $u$. Write $C_i$ for the coordinates and $s$ for the rank. For a tuple $a$ of $s$ rows let $\Delta_a$ be the determinant of their coordinates.

Given any finite collection of tuples, evaluate at $s$ columns where the basis and all selected rows are integral and bounded and the basis evaluation matrix is invertible. Such columns [exist](SigmaMastPaper.lean#L82) by independence of the germs. Its determinant $D$ is a nonzero integer, and $D$ and all $D\Delta_a$ in the collection are [bounded](SigmaMastPaper.lean#L204) in absolute value by $M^{sd+1}$. Cramer's rule gives
$$
 \Delta_a F_j(n)=\sum_i\Delta_{a[i\gets j]}F_{a_i}(n).
$$

1. **Ordinary size.** Some tuple has determinant one. A [near maximum](SigmaMastPaper.lean#L358) of $|\Delta_a|$ within a factor $M$ exists, since successive improvements by that factor cannot continue for more than $sd+1$ strict increases. Applying the identity to this tuple transfers a rowwise bound $2X/M^2$ to a [simultaneous strict bound](SigmaMastPaper.lean#L435) of $X$ for every row. For primes in the chain, $X=a_0q_0^2$ works because every [fixed shift](SigmaMastPaper.lean#L479) has state at most $2X$.
2. **Denominators.** For a finite collection $S$, let $c(S)$ be the least common denominator of its determinants. It divides $D$, so [the same bound](SigmaMastPaper.lean#L721) holds. Choose $S$ so that $c(T)^\ell<M c(S)^\ell$ for [every finite collection](SigmaMastPaper.lean#L752) $T$. Adjoin the basis tuple to $S$. Work on a single set where all rows of these tuples are integral. Given any finite set of further rows $j$, enlarge to $T$ containing their replacements in each tuple. Then $c(T)F_j$ and $c(T)\Delta_a F_j$ for all selected $a$ are integral by the identity. Dividing by $c(S)$ gives a [common clearing factor](SigmaMastPaper.lean#L834) less than $M^{1/\ell}$. The set in $u$ is independent of those further rows, though it may depend on $\ell$.

## Applying the estimates

The [previous construction](MOVING.md) gives finite-rank predictions at repeated shifts. At the first possible disagreement all earlier inputs are actual primes or one. Only primes with $p^\ell<M$ can divide the remaining denominators. The rules give integrality there outside the list. The previous uniform valuation theorem tests every prime on the list, and the residue condition at three fixes the sign. The ordinary bound excludes a predicted square root of absolute value one. Thus the predictions [agree everywhere](SigmaMastPaper.lean#L1091), giving the same contradiction with the recurrence obstruction.

## Verification

First check the three files through [SigmaPipePaper.lean](MOVING.md#verification). In the same environment run

```sh
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o SigmaMastPaper.olean SigmaMastPaper.lean
leanchecker --verbose SigmaMastPaper
```

Lean 4.33.1 and 4.34.1 passed these checks on identical source, SHA-256 `842688d8e65e56c1143cef492b3b8b95374200a5eca1321387a5459b9314b542`. All five printed axiom lists contain only `propext`, `Classical.choice`, and `Quot.sound`.
