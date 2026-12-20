# One equation for every four signed differences

Take the prime chains in [Erdős 409, R2.H2.R3.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2). Each $a_i,q_i$ is a prime greater than $N$, with $a_i\equiv 1\bmod 12$ and $q_i\equiv 2\bmod 3$. Write
$$
X_i=a_iq_i^2\le N^5,\qquad X_{i+1}+1=(a_i+1)(q_i^2+q_i+1).
$$

## Theorem

[**SigmaFir.four_differences**](SigmaFirPaper.lean#L542) proves the following for every positive integer $k$ and nonnegative integer $m$. There are $L>m$ and $D$ such that at every sufficiently large level $N$ one can choose a list of at most $N^{1/k}$ nonzero rational polynomials in four variables of total degree at most $D$.

Every chain of $L$ transitions admits a position $i\le L-m$ and **one polynomial $P$ on the list** such that
$$
P(u_1-v_1,u_2-v_2,u_3-v_3,u_4-v_4)=0
$$
for all eight choices from $\{0\}\cup\{a_j,q_j,X_j:i\le j\le i+m\}$. The entries can repeat. There are no exceptional chains. In particular the equation applies simultaneously to both components of any two consecutive-step differences chosen in the window.

The [previous result](FIVE.md) needed five arguments. Bounding the number of actual adjacent difference pairs by a power strictly below one remains open.

## Exact coefficients at a fixed level

Consider an ultrafilter sample of arbitrarily long chains. The levels tend to infinity, and the chain conditions hold for each fixed prefix on a set in the ultrafilter. Let $D_0$ be the field in the rational ultrapower obtained by taking one rational value per level, without a height restriction. Let $K$ allow a choice from a subpower list at each level, and let $F\subset K$ be the [table constants](TABLES.md) with logarithmic height $O(\log N)$.

Suppose $X_0$ cannot be read on subpower lists. [**SigmaElm.five**](SigmaElmPaper.lean#L489) proves that every finite prefix has transcendence degree at most four over $D_0$. It also works with a shared label if $X_0$ still escapes subpower lists given that label.

1. Start with $X_0$ and [select](SigmaCedarPaper.lean#L856) input primes $q_j$ in time order, keeping the ones which supply new independent differentials over $\mathbb Q$. The [six-coordinate theorem](RANK.md) allows at most four selected primes. If there were five independent observations over $D_0$, there would have to be exactly four selected primes, and these together with $X_0$ would remain independent over $D_0$.
2. A selected state $X_j$ is algebraic over $X_0$ and the strictly earlier selected primes, even when the selected positions are not consecutive. Their dual derivatives therefore [annihilate the state](SigmaCedarPaper.lean#L332) when required in the triangular Jacobian estimate. This extends the [congruence argument](SAVING.md) to a selection with gaps. Each selected $q_j$ still contributes its own successor $q_{j+1}$.
3. For a broad sample, [finite-dimensional trimming](SigmaCedarPaper.lean#L108) and affine selection already give a contradiction. For an arbitrary sample escaping subpower lists, [decrease the modulus scale](SigmaElmPaper.lean#L27) to $M=\lfloor N^{1/(k+1)}\rfloor$ for a suitable fixed $k$. The [new selection](SigmaElmPaper.lean#L80) gives a modulus $Q\le M$ with $M^2\le Q^3$. In every selected row,
$$
\log Q+\log q_0-\log X_0+\sum_{j\ {\rm selected}}\log q_{j+1}\ \ge\ \log Q\ \ge\ \frac{\log N}{3(k+1)}.
$$
The [positive gain](SigmaElmPaper.lean#L293) suffices because one can choose enough independent rows to pay for the shared parameters. This rules out the proposed independence.

## From four to three

Assume a forward-stable family of samples has four independent coordinates over $K$ in every window of a fixed length, in every ultrafilter refinement. A [small table of initial states](SigmaLimePaper.lean#L567) would determine all the coordinates by prime factorization and the recurrence. Hence the exact coefficient theorem applies.

For each larger fixed width, there is a [common equation](SigmaLimePaper.lean#L250) in five arguments, with the same coefficients for every shift. To see this, lift each equation over $D_0$ to a polynomial with rational sequences as coefficients. [Keep one coefficient nonzero at every level](SigmaLimePaper.lean#L81). Products preserve nonvanishing after specialization to any ultrafilter. Failure of a single common equation would then yield an ultrafilter avoiding every equation, contradicting the exact coefficient theorem. Forward shifts preserve the level.

In each block normalize any four independent coordinates to the same four indeterminates. Every other entry must be a [root of one fixed nonzero polynomial](SigmaLimePaper.lean#L385) in the resulting common overfield. Thus the [list of normalized blocks](SigmaLimePaper.lean#L481) is finite. Equality of two normalized blocks preserves all affine relations over $F$. This contradicts the [infinite variation of affine relations](BIRCH.md).

Consequently some [sampled window has transcendence degree at most three](SigmaLimePaper.lean#L714) over $K$. The [last step](SigmaFirPaper.lean#L438) specializes the relations on four signed differences and uses a forward-stable filter of counterexamples to obtain the finite statement.

## Reproduction

Use the [pinned sources](README.md#reproduction) and retain the sibling directory `Erdos409Tone`. The [checker](check_fir.py) verifies the source hashes and axiom reports and runs kernel replay for 916 external modules and 1,513 application modules.

~~~sh
python3 -u check_fir.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 4
~~~
