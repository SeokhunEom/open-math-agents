# Affine lines in the differences alone

Put $\Phi(x)=x^2+x+1$. Take [four pairs](SigmaArcAll.lean#L3031) of primes $q_i,a_i>N$, $0\le i\le 3$, satisfying

$$q_i\ne a_i,\qquad q_i\equiv2\bmod 3,\qquad a_i\equiv1\bmod12,\qquad a_iq_i^2\le N^5,$$

$$a_{i+1}q_{i+1}^2+1=(a_i+1)\Phi(q_i)\qquad(0\le i<3).$$

The [record](SigmaArcAll.lean#L5754) consists of the three successive pairs $(q_{i+1}-q_i,a_{i+1}-a_i)$. Both $q_0$ and $a_0$ are free.

## Results

Fix any affine line $U+\mathbb Q V$ in these six coordinates, allowing the degenerate case $V=0$. The vectors $U,V$ may depend on $N$. For all sufficiently large $N$, with one threshold independent of $U,V$,

* The number $M$ of [distinct difference records](SigmaArcAll.lean#L6089) on the line satisfies $M^{24}\le N^{23}$.
* The number $J$ of [distinct records of all four prime pairs](SigmaArcAll.lean#L6155) on the line satisfies $J^{48}\le N^{47}$.

For [a collection of $L$ lines](SigmaArcAll.lean#L6197), a single list $S$ of first difference pairs satisfies $|S|^{24}\le L^{24}N^{23}$. More generally, fix an integer $h\ge0$ and suppose $L^{24(h+1)}\le N^h$. Then $|S|^{24h+24}\le N^{24h+23}$. This [hits longer chains](SigmaArcAll.lean#L6214) whenever some three-transition window has its record in the collection. The window may depend on the chain.

These are special cases relevant to [H3](https://github.com/lefttosolve2/open-math-agents/pull/285538). General subspaces in H3 can have more independent directions. The [earlier rank-one theorem](RANKONE.md) gives a stronger constant bound for linear lines through the origin using a longer window.

## From differences to local equations

Write $B=\lfloor N^{1/24}\rfloor$, so $B^{24}\le N\le B^{25}$ for large $N$. A base is at most $B^{50}$, a cofactor at most $B^{75}$, and [one of each pair](SigmaArcAll.lean#L4515) is at most $B^{42}$.

If one difference pair is constant, a [signed divisor](SigmaArcAll.lean#L5904) determines the incoming base at that position. For each such base, summing the differences puts the four bases and the three cofactor displacements on a line. The [earlier estimate](GRAPH.md) gives a second divisor bound. This handles [stationary projections](SigmaArcAll.lean#L6020). The signed divisors at the first position, combined with [unique recovery](SigmaArcAll.lean#L6122), give the full prime count from the difference count.

Otherwise choose [one varying coordinate](SigmaArcAll.lean#L5843) as the integer parameter $t$. In a finite set of distinct records, $t$ and each of the three pairs are injective. Every difference is affine in $t$. Two records give one common interpolation denominator.

Let $x=q_0$, and let $(h,k),(g,l)$ be the first two pairs of differences. With $D_h(x)=(2h-1)x+h^2-1$, eliminate $a_1$ to get

$$[x^2+x-k\Phi(x)]D_g(x+h)-[(x+h)^2+x+h-l(x+h+g)^2]D_h(x)=0.$$

This [cubic or lower degree polynomial](SigmaArcAll.lean#L5173) is nonzero. At the root of $D_h$ the first bracket, multiplied by $(2h-1)^2$, is $(1-k)(h^2-h+1)^2-(2h-1)^2$. This is nonzero for integral $k$ and $|h|\ge6$. The other factor is nonzero there as well, since $|2h-1|,|2g-1|\ge11$ and the two poles cannot coincide for these integral gaps. See [the evaluation](SigmaArcAll.lean#L5096).

Differentiate if needed to select a [simple equation](SigmaArcAll.lean#L5196) at $x$. A [fixed number of candidate primes](SigmaArcAll.lean#L5583) in $[B^{22},C B^{22}]$ suffices to avoid the interpolation denominator, the derivative at $x$ and $D_h(x)$. Their product has polynomial height. Work at one such prime $p$ and fix the equation, $t\bmod p$ and $x\bmod p$. For each $t\bmod p$, the [number of possible root residues](SigmaArcAll.lean#L5648) is bounded by the degree of the chosen equation.

On each resulting [packet](SigmaArcAll.lean#L4484), all coordinates are polynomial in $t$ modulo $p^j$ for every fixed $j$. This follows by [Newton lifting](SigmaArcAll.lean#L5296) for the initial base, then [division by a unit](SigmaArcAll.lean#L5237) for the initial cofactor. The differences give the remaining primes.

## Local determinant and small sets

The key [packet bound](SigmaArcAll.lean#L4730) is $n^2<B$ for the packet size $n$. Since there are $O(B^{22})$ packets, [summing](SigmaArcAll.lean#L5690) gives $M\le B^{23}$ for large $B$.

Take coordinates $X,Y$ bounded in modulus by $B^u,B^{75}$. Form the $40m$ columns $X^iY^j$ for $0\le i<40$ and $0\le j<m$. Each determinant of $40m$ rows is [divisible](SigmaArcAll.lean#L257) by $p^{\binom{40m}{2}}$ by the Vandermonde factors on one residue class. Its absolute value is at most

$$(40m)!\,B^{um\binom{40}{2}+75\cdot 40\binom{m}{2}}.$$

For $(u,m)=(42,2),(50,3)$ the exponent is respectively $68520,126000$, below $69520,157080$. Thus [both rectangles](SigmaArcAll.lean#L310) give zero determinants.

Suppose there were arbitrarily large scales with $n^2\ge B$. Take an ultrafilter on the samples [avoiding sets](SigmaArcAll.lean#L3675) whose cardinalities $s$ per packet satisfy $s^d=O_d(B)$ for every positive $d$. In the resulting ordered field of rational germs, let $K$ be the fraction field of the [integer germs](SigmaArcAll.lean#L3798) of polynomial height listed by such small sets. Localize the ring of all integer germs at these nonzero supported denominators, obtaining $J$. The [divisor estimate](SigmaArcAll.lean#L3931) makes every factor in $J$ of a nonzero element of $K$ itself an element of $K$.

It follows that $z\in J$ outside $K$ is transcendental over $K$, and every element of $J\cap K(z)$ is [polynomial in $z$](SigmaArcAll.lean#L435). Indeed a reduced denominator must be a unit in $J$ by Bézout. The [matrix descent](SigmaArcAll.lean#L4022) uses spanning rows chosen separately in each packet. Their entries are supported on singleton lists, so the vanishing determinant yields coefficients in $K$. The dependence is of degree below $m$ in $Y$. The [small-coordinate restriction](SigmaArcAll.lean#L4553) keeps exactly the required germs even if only part of the packet satisfies the size bound.

## Why the resulting polynomial profile is impossible

An affine base over $K$ in the parameter $t$ would put the earlier four-base observations on [negligibly many rational lines](SigmaArcAll.lean#L4435), contradicting injectivity of the first pair. In particular every base lies outside $K$.

At least one coordinate $z$ with the width-two dependence lies outside $K$. Otherwise all cofactors belong to $K$. With constant cofactors, the next base generates a genuine quadratic extension of the function field of the preceding one. Comparing the middle base coefficient in two consecutive equations gives [a contradiction](SigmaArcAll.lean#L1232).

The [width-two relation](SigmaArcAll.lean#L520) makes every coordinate a polynomial in $z$. Reversing the roles in a dependence shows that [the polynomial degree](SigmaArcAll.lean#L578) is below the width. All bases have degree one or two. Whenever a base is quadratic, its cofactor has degree at most one.

* A linear base followed by a quadratic one forces the next cofactor $b$ to be constant by degree conservation. [Reduction modulo $\Phi$](SigmaArcAll.lean#L748) forces $3bu^2=4$, excluded by [the rational square test](SigmaArcAll.lean#L4074).
* Two quadratic bases force a constant cofactor difference $k$. With both cofactors constant, [differentiation](SigmaArcAll.lean#L777) contradicts the degree bound. With linear cofactors, evaluating at the roots of $a+1$ and $a+k$ gives $k<1$ and $(1-k)\Phi(x)=1$. This is [impossible](SigmaArcAll.lean#L843) since $|k|\ge1$ and $\Phi(x)\ge3/4$.
* Hence the last three bases are linear. If $t$ had degree at least two, the last two base gaps would be constant. [Eliminating](SigmaArcAll.lean#L1050) the common cofactor now gives $tG(q_1)=F(q_1)$ with $\deg F\le3$ and [the gap bound](SigmaArcAll.lean#L999) gives $\deg G\ge2$. Thus $t$ is linear, making $q_1$ affine in $t$.

This proves the [abstract obstruction](SigmaArcAll.lean#L1405) used in the [packet construction](SigmaArcAll.lean#L4693).

## Reproduction

[SigmaArcAll.lean](SigmaArcAll.lean) imports only Mathlib. Use [Mathlib for 4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) or [Mathlib for 4.34.1](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).

~~~sh
python3 check-arc.py --lean /path/to/toolchain/bin/lean --mathlib /path/to/mathlib4
~~~

For a Lake dependency add `--packages /path/to/project/.lake/packages`. The script checks the digest, compiles with warnings as errors, compares [331 axiom reports](checks/SigmaArcAll.axioms.txt) and runs leanchecker. See [4.33.1](checks/arc-4.33.1.log) and [4.34.1](checks/arc-4.34.1.log).
