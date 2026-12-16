# Rational prediction in both directions

Let $m$ be any fixed nonnegative integer. Consider [chains](SAVING.md) of $m+3$ transitions, writing $X_j=a_j q_j^2$. Require $X_j\le N^5$ at every position and $a_j,q_j\le N^{10/9}$ for $0\le j\le m+2$.

[**SigmaReverse.logarithmic**](SigmaReverseLogarithmic.lean) gives positive integers $k,L,d$ depending only on $m$. At every sufficiently large $N$ there is a set of at most $N^{k/(k+1)}$ exceptional initial states $X_0$ and a list of at most $L(\lfloor\log_2(N^5+1)\rfloor+1)$ plans. Each plan has two rational rules per position $0\le j<m$. For each chain outside the exception set, **one plan** gives all the following predictions:

* At every position $j<m$, the forward rule gives $q_{j+2}$ from $(a_j,q_j,q_{j+1})$.
* At all but at most **two** positions $j<m$, the backward rule gives $q_j$ from $(a_{j+1},q_{j+1},q_{j+2})$.

Each successful rule is a ratio of two rational polynomials of total degree at most $d$, with nonzero denominator at the input. The exceptional positions may depend on the chain. The [formal predicate](SigmaReversePrograms.lean) permits the rule itself to depend on the position. For a given additional equation on $(X_0,q_0,q_1)$ of bounded individual degrees, a [constant number of plans](SigmaReverseEquations.lean) suffices outside a power-saving set of starting pairs.

## Why only two positions can fail

Work with a [broad sample](TABLES.md). Write $C$ for the bounded-height table field and $F\subseteq C$ for the relatively algebraically closed field determined by the level and the prescribed state equation. Set
$$K_j=F(a_j,q_j,q_{j+1}).$$
The [forward prediction result](MENUS.md), applied after [propagating algebraicity](SigmaSurfaceRankPropagation.lean), gives $q_{j+2}\in K_j$. Since $a_{j+1}$ is recovered from the transition, [we have](SigmaReverseFields.lean) $K_{j+1}\subseteq K_j$. These fields all lie in the relative algebraic closure of $F(a_m,q_m)$.

Count the integer observations in a field that remain linearly independent over $F$ after multiplication by **all** monomials in $a_m,q_m$. We use only observations bounded in absolute value by a fixed power of $N$.

1. At position $m$, [the two primes](BOTH.md) give [three such observations](SigmaReverseInitial.lean), namely $1,q_{m+1},q_{m+1}^2$.
2. Go backwards one position. If $q_j\notin K_{j+1}$, include both the previous observations and their multiples by $q_j$. This [doubles the count](SigmaReverseDouble.lean) since a relation involving the new copies would put $q_j$ in $K_{j+1}$.
3. The [two-dimensional determinant bound](DEGREE.md) limits the count to [seventeen](SigmaReverseCap.lean). Indeed, the base pair at $m$ is algebraically independent over $C$. Linear independence over $F$ of selected columns in the relative algebraic closure of $F(a_m,q_m)$ transfers to $C$. Eighteen independent layers would violate the determinant estimate.

Three failures would therefore give $3\cdot2^3=24>17$. This proves [the bound of two](SigmaReverseTower.lean). Expressing the field inclusions by rational functions, [combining their labels](SigmaReverseSimultaneous.lean) and using compactness gives uniform degree and list bounds. Finally use the [coarse list](SAVING.md) of state equations.

The theorem allows many inputs to the rational rules, so it does not yet count all chains or prove termination. See [reproduction instructions](README.md) and the [kernel replay log](checks/replay-reverse.log).
