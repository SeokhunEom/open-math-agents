# A power gain above cubic growth

Put $x_0=n>1$ and $x_{j+1}=\sigma(x_j)-1$. Suppose every divisor $a$ of each $x_j$ with $\gcd(a,x_j/a)=1$ is congruent to $0,1,4$ or $9$ modulo $12$.

[**SigmaPowerGrowth.eventual**](SigmaPowerOrbit.lean#L41) supplies absolute positive $d$ and a common threshold $J$. For every such $n$, some $x_i$ is squarefree or

$$x_j^d>j^{3d+1}\qquad(j\ge J).$$

In particular [**subsequence**](SigmaPowerOrbit.lean#L60) gives a squarefree term whenever, for every positive integer $e$, arbitrarily large $j$ satisfy $x_j^e\le j^{3e+1}$. These are partial results for R2.H2. The exponent is not explicit. Ruling out orbits with sustained faster growth remains open.

## A count for six transitions

Take a finite family of [prime chains](SigmaSieveAll.lean#L1614) at level $N$. A chain has seven pairs $(q_j,a_j)$ of distinct primes greater than $N$, with $a_j\equiv1\bmod 12$, $q_j\equiv2\bmod3$, $a_j q_j^2\le N^5$ and

$$a_{j+1}q_{j+1}^2+1=(a_j+1)(q_j^2+q_j+1).$$

Assume the pairs in each fixed column $0\le j\le4$ distinguish the members of the family. Require $q_j,a_j\le bN$ for $0\le j\le5$.

* [**SigmaPowerFamily.count**](SigmaPowerFamily.lean#L51) gives $o(N)$ members for every positive integer multiplier $b=B(N)=N^{o(1)}$.
* [**uniform**](SigmaPowerFamily.lean#L63) gives, for each integer $k>0$, integers $e>0,T$ such that $k$ times the size of the family is less than $N$ whenever $N\ge T$ and $1\le b^e\le N$. The exponent may depend on $k$.

The second statement follows from the first by selecting a subpower sequence of counterexamples if uniformity fails. The proof of the first addresses concentrations on the local curves in the [strip argument](STRIP.md). It uses the next pair as well as the pair in the current column.

## From thin strips to an exact polynomial identity

Suppose the first count fails. The [dense sampling argument](SigmaDenseAll.lean) selects a limiting sample. At any of the first four transitions write $(q,a)$ for its source and $(r,b')$ for its destination. Two more transitions are available, so the destination is [algebraically independent over the field of negligible height](SigmaSparseVisit.lean). Here is the key use of this independence.

1. Pick either input coordinate $x$ and call the other one $y$. Suppose there are no large fibres over $x$ and none of the projections to $(x,y),(x,r),(x,b')$ satisfies the wide strip condition. Then $x$ avoids lists of size $o(N)$. In strips of a common width $\lfloor N^{1/e}\rfloor$, all three projections admit [local polynomial relations](SigmaSparsePartition.lean). The [simple root construction](SigmaSparseSimple.lean) arranges nonvanishing derivatives in the second coordinate.
2. In each strip choose a prime $p$ just below the width, avoiding divisors of all three derivatives. The possible primes come from a bounded list for each fixed choice of exponents. Counting [roots in the residue fields](SigmaSparseRoots.lean) gives [sublinearly many labels](SigmaSparsePrime.lean) consisting of the strip, the prime and the four residues. A typical sample therefore [starts arbitrarily long increasing packets](SigmaSparsePacket.lean) in one label. Simple roots give a polynomial in $x$ modulo each prescribed power of $p$ for each other coordinate.
3. [Diagonal selection](SigmaSparseDiagonal.lean) yields infinitely many rows in an ultraproduct. There is a fixed $k$ with $p^k\ge N$, and every gap between two selected inputs is $p$ times a nonzero integer of subpower size. These quotients are units in the ring allowing denominators of negligible height. [Newton interpolation](SigmaNewton.lean) then turns the congruences into [exact polynomials](SigmaNewtonGrid.lean) for $y,r,b'$ in $x$. At each step one removes a factor of $p$ and a unit from the divided difference. The height bound makes the final difference zero.
4. The transition holds at infinitely many distinct inputs, hence as a [polynomial identity](SigmaNewtonTransition.lean#L40). Reduce it modulo $X+1$ for $x=a$, or modulo $X^2+X+1$ for $x=q$. The two output polynomials become units. In the quadratic case, taking norms and using positive definiteness bounds both coefficients of each remainder. The [local argument](SigmaLocalBlock.lean) forces both output values to be affine functions of $x$ over the field of negligible height, which contradicts independence.

Thus for either choice of $x$ there are large fibres or at least one of the three projections is wide. This [alternative](SigmaSparseBreadth.lean) suffices to transport the normalized derivations through the transition. The [four consecutive frames](SigmaCrossFrames.lean) are incompatible by the [algebraic obstruction](NOFRAMES.md).

## From the count to the orbit

If $x_{4096N}\le bN^3$ with $b$ in the uniform range for $k=1$, split the interval from $2048N$ to $4096N$ into $256N$ blocks of length eight. Each sufficiently slow block yields a six-transition chain. Strict increase supplies distinctness in each column, so fewer than $N$ blocks are slow. [Summing the gains](SigmaPowerScale.lean) gives $256x_{2048N}\le x_{4096N}$.

For suitable absolute $D,K>0$, any failure of $j^{3D+1}<Kx_j^D$ puts $N=\lfloor j/4096\rfloor$ in this range and gives an earlier index $i$ with $j\le4i$ and $256x_i\le x_j$. Since $4^{3D+1}\le256^D$, this [descends to a smaller failure](SigmaPowerGrowth.lean). Taking $d=2D$ and $J=K^2$ absorbs the constant.

See the [reproduction instructions](README.md#reproduction) and [kernel replay log](checks/replay-power.log).
