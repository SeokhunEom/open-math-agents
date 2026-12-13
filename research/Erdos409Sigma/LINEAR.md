# Linear subspaces for vectors satisfying a common polynomial relation

## The prime-chain consequence

Fix $h>0$. The [quintic theorem](SigmaLinearAll.lean#L1104) gives an explicit dimension bound
$R=(80(h+1)+2)^7+1$. For any fixed length $k$ and all sufficiently large $N$, there is a collection $\mathcal S$ of rational subspaces of $\mathbb Q^{2k}$ with the following properties.

* $|\mathcal S|^h\le N$. Each $V\in\mathcal S$ has dimension less than $R$.
* Each such $V$ comes with an integer $p>1$, $p^h\le N$. On **every** ordered list of $R$ coordinates, some nonzero integer vector with entries of magnitude less than $p$ annihilates the projection of the entire subspace. Here the list can have repetitions. For distinct coordinates this gives a nontrivial equation in the ambient space.
* For every chain of $k+1$ transitions satisfying the hypotheses of [the third reduction](https://github.com/lefttosolve2/open-math-agents/pull/265550), the vector of pairs $(q_{i+1}-q_i,a_{i+1}-a_i)_{0\le i<k}$ belongs to some $V\in\mathcal S$.

The [more general version](SigmaLinearAll.lean#L1058) covers all pairwise differences of entries from $\{0,a_i,q_i,a_i q_i^2:0\le i\le k\}$ simultaneously, under weaker arithmetic hypotheses. Both use the [constraint on six observations](RANK.md). The threshold on $N$ may depend on the length.

## A cover for arbitrary integer vectors

Let $I$ be any finite set, $d,m,h$ positive integers, and $P\in\mathbb Q[T_1,\ldots,T_d]$ nonzero. Consider integer vectors $x$ with $|x_i|\le N^m$ and $P(x_{i_1},\ldots,x_{i_d})=0$ for every ordered choice of $d$ coordinates. The [cover theorem](SigmaLinearAll.lean#L993) has the same conclusion for this set, with
$R=(2m(d+2)(h+1)+2)^{d+1}+1$.
The threshold on $N$ may depend on $I,P,d,m,h$, while $R$ depends only on $d,m,h$. Here is a proof outline.

### Selecting simple roots

[Clear denominators](SigmaLinearAll.lean#L179). Regard the polynomial as univariate in the first variable. If the leading coefficient vanishes for every choice of the other variables, repeat the argument on that nonzero coefficient in one fewer variable. Otherwise fix parameters from the entries of $x$ on which it survives. Every coordinate is now a root of the same nonzero univariate polynomial. At a multiple root, differentiate until the root is simple. [This procedure](SigmaLinearAll.lean#L125) supplies a fixed finite list of integer polynomial families $Q(w,T)$ with at most $d$ parameters. For each $x$ one uses the same parameter vector $w$ for every coordinate, padding by zeros as needed. The choice of $Q$ can depend on the coordinate.

### Finding a usable prime

Put $j=(d+2)(h+1)$, $B=\lfloor N^{1/j}\rfloor$, $H=2jm$ and $t=H+2$. Then $N^m\le B^H$ for large $N$. The absolute product of the chosen derivatives at the respective coordinates is a positive integer at most $B^K$, for a fixed $K$. Choose $K+1$ primes in successive dyadic intervals above $B$ by Bertrand's postulate. At least [one avoids this product](SigmaLinearAll.lean#L814). Thus every chosen root remains simple modulo that prime $p$.

### Polynomial lifting

For a fixed parameter residue $u$ modulo $p$, and a simple root $v$ of $Q(u,T)$, [choose a polynomial](SigmaLinearAll.lean#L264) $F$ that agrees with all corresponding roots modulo $p^t$. Start with an integer representative of $v$. Replacing $F$ by $F-cQ(w,F)$, with $c$ inverse to the derivative at $(u,v)$ modulo $p$, adds at least one digit of precision. Translate the parameters by a fixed lift of $u$ so the new parameters are all divisible by $p$.

For each prime, there are $p^d$ possible parameter residues. For each coordinate the number of polynomials needed at a residue is at most the sum of the univariate degrees of the families. After [choosing these polynomials](SigmaLinearAll.lean#L644), we have at most $C B^d$ classes in all, where $C$ is independent of $N$.

### An exact relation on a class

Choose $R=t^{d+1}+1$ coordinates, with associated approximating polynomials $F_i$. Form the $p^R$ linear combinations of these polynomials with integer coefficients from $0$ to $p-1$. Record, modulo $p^t$, just the coefficients of monomials whose individual exponents are all less than $t$. Since the parameters are divisible by $p$, the [record](SigmaLinearAll.lean#L298) determines the value modulo $p^t$. There are at most $p^{t\cdot t^d}$ records.

Two different coefficient lists agree on that record. Their difference gives a congruence valid throughout the class. The magnitude of the corresponding combination of coordinates is at most $2R p B^H < p^t$ for sufficiently large $B$. This gives [an exact equality](SigmaLinearAll.lean#L424). It extends to the rational span. [Row and column ranks](SigmaLinearAll.lean#L484) now show that the span has dimension below $R$.

Finally, for large $B$, both $(C B^d)^h$ and $p^h$ are at most $B^j\le N$. This proves the claimed bounds. [Reproduction instructions](README.md#reproduction) apply to the combined file.

## What remains

The covering argument alone gives no sublinear bound for the number of pairs contributed by one space. A sufficient next step would be a uniform power saving $1/(e+1)$ for a hitting list inside each space, with length allowed to depend on $R$. Choosing $h=2(e+1)$ would then retain half this saving on taking the union.
