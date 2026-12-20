# Reducing the hitting problem to large cofactor products at every edge

Use the exact prime chains of [Erdős 409, step R2.H2.R3.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2). At every site the distinct primes $a_i,q_i>N$ satisfy $a_i\equiv1\bmod12$, $q_i\equiv2\bmod3$, and
$$
X_i=a_iq_i^2\le N^5,\qquad X_{i+1}+1=(a_i+1)(q_i^2+q_i+1)
$$
at each transition. A hit at $i$ means that $(q_{i+1}-q_i,a_{i+1}-a_i)$ belongs to the given list.

## Result

Fix integers $0\le\alpha<\beta$ and $h\ge0$. Mark an edge if
$$
(a_i a_{i+1})^\beta\le N^{2(\beta+\alpha)}.
$$
By [**SigmaOak.differences**](SigmaOakPaper.lean#L408), there are constants $L>h$ and $d>0$ such that, at every sufficiently large level $N$, one set of at most $N^{d/(d+1)}$ actual signed pairs hits every length-$L$ chain having at least one mark in every $h+1$ consecutive edges. The other edges are unrestricted. The [state version](SigmaOakPaper.lean#L378) uses a single list of $X_i$ with $i<L$.

Consequently [**SigmaOak.reduction**](SigmaOakPaper.lean#L456) proves that the unrestricted hitting problem is equivalent, for **each** fixed $\alpha<\beta$, to its restriction to chains satisfying
$$
(a_i a_{i+1})^\beta>N^{2(\beta+\alpha)}\qquad\text{at every edge}.
$$
For example take $\alpha=99$, $\beta=100$ to restrict to products exceeding $N^{3.98}$. Indeed, given a hitting result on length-$h$ unmarked chains, take the union of its list with the bounded-gap list. A chain missed by the second list contains $h+1$ consecutive unmarked edges. A fixed union of two power-saving lists retains a power saving. The all-large case is open.

## Why a single mark matters

Work along an ultrafilter, at levels tending to infinity. A broad state avoids all lists of size $N^{1-\delta}$ for fixed $\delta>0$. Use the [two coefficient fields](FOURDIFF.md) $D_0$ and $K$ of rational sequences given respectively by a single value per level and by subpower lists of values per level.

1. At one marked edge with broad input, [the pair $(a_0,q_0)$ is independent over $K$](SigmaAspenPaper.lean#L278). The [moving-curve argument](RIGIDPATHS.md) needs a bound on the two cofactors for its cubic charts. A single mark supplies both bounds since each prime exceeds $N$. It also bounds at least one of the two cofactors for the quadratic charts. This is the [one-edge version](SigmaAspenPaper.lean#L34) of the chart selection.
2. [Start with $X_0$](SigmaAspenPaper.lean#L421) and select additional independent $q_j$ in order over the polynomial-height part of $D_0$. The first selected input must be $q_0$. If a second one occurs at $j>0$, the [gain condition](SigmaAspenPaper.lean#L369) holds even when $j$ is far from zero. Indeed $X_0<X_1$ implies $(a_0 q_0)^\beta\le N^{\beta+\alpha}q_1^\beta$. Thus
$$
X_0^\beta N\le (Nq_0 q_1 q_{j+1})^\beta .
$$
3. To apply the [congruence estimate](SAVING.md) at nonconsecutive selected positions, the states must be algebraic over the start and earlier inputs with the common coefficients allowed. [Extract a finite set](SigmaMaplePaper.lean#L255) of coefficients witnessing these dependencies. They have polynomial height and are the same in all selected copies. [Choose the copy count](SigmaMaplePaper.lean#L420) after computing their total logarithmic cost. This gives a contradiction to the second selection. Hence [the whole suffix](SigmaAspenPaper.lean#L546) has rank at most two over $D_0$.
4. In a forward-stable family of counterexamples with all states broad, each ultrafilter sees a mark by time $h$. Every finite block after that delay has exact rank at most two. However, every window of $h+1$ sites there contains the source of another mark and therefore has rank at least two over $K$. By the [rank drop](SigmaPinePaper.lean#L98), these two assertions [cannot coexist](SigmaOakPaper.lean#L198). The obstruction uses finite affine patterns as proved in [Birch](BIRCH.md). Finally, avoiding all power-saving state lists gives just such a stable family, and each state determines its outgoing difference by prime factorization.

## A separate three-variable result

[**SigmaSpruce.three_differences**](SigmaSprucePaper.lean#L434) applies when every $h+1$ consecutive sites contain some $i$ with
$$
N X_i^D\le(N^4 q_i)^D
$$
for fixed $D>0$. This holds in particular if every $X_i\le N^{5-1/D}$, or if every such window contains a $q_i\ge N^{1+1/D}$. For any fixed window length $m$ and positive integer $k$, there are a fixed longer length and a degree bound. At each sufficiently large $N$, take a power-saving exceptional list of signed pairs and at most $N^{1/k}$ nonzero bounded-degree ternary rational polynomials. Every qualifying chain of the longer length is hit by the first list or has a window of $m$ transitions with **one** listed polynomial vanishing on every ordered triple of differences of members of $\{0\}\cup\{q_i,a_i,X_i\}$ in that window. This uses the [general exact rank bound](SigmaMaplePaper.lean#L878) with three selected inputs.

## Reproduction

Use the [pinned sources](README.md#reproduction) and retain the sibling directory `Erdos409Tone`. The [checker](check_oak.py) verifies the source hashes and axiom reports and runs kernel replay for 916 external modules and 1,518 application modules.

~~~sh
python3 -u check_oak.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 4
~~~
