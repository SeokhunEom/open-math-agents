# Integer points on a moving plane curve

For each fixed $n>0$, take any nonzero integer polynomial $P(X,Y)$ of degree less than $n$ in each variable. The polynomial and its coefficients may change with the scale and with the sample. For all sufficiently large integers $B$ depending only on $n$, take any set of nonnegative integer zeros in one of these boxes.

| Box | Allowed graphs $y=f(x)$, with $f$ over $\mathbb Q$ |
| --- | --- |
| $x,y\le B^{42}$ | [Constant or affine](SigmaMovingAll.lean#L971) |
| $x\le B^{42},\ y\le B^{50}$ | [Degree at most two](SigmaMovingAll.lean#L976) |
| $x\le B^{42},\ y\le B^{75}$ | [Degree at most three](SigmaMovingAll.lean#L981) |

In each row, at most $n$ vertical lines and at most $n$ of the indicated graphs cover the sample except for at most $B^{23}$ points. The [statement](SigmaMovingAll.lean#L949) uses [a rectangular array of integer coefficients](SigmaMovingAll.lean#L720) and the [cover predicate](SigmaMovingAll.lean#L925). The covering graphs need not be components of the original polynomial.

## Prime-chain application

Take $B=\lfloor N^{1/24}\rfloor$ so that $B^{24}\le N\le B^{25}$ for large $N$. For the [quintic reduction](https://github.com/lefttosolve2/open-math-agents/pull/265550) the primes satisfy $q,a>N$ and $aq^2\le N^5$. Thus $\min(q,a)^3\le N^5$, $q\le N^2$ and $a\le N^3$. With the smaller coordinate first, the cases $q\le a$ and $a\le q$ fit the cubic and quadratic rows respectively. The exceptional sets each have size at most $N^{23/24}$. The earlier [fixed-curve theorem](CURVE.md) uses a list of graphs independent of scale. Here the graphs can move. Neither result establishes that the required prime pairs are concentrated on curves.

## Proof

1. [Eliminate columns](SigmaMovingAll.lean#L602) of the matrix of evaluated monomials. Starting with any nonzero integral dependence, this gives another dependence with coefficients of size at most $B^{O_n(1)}$ independently of the number of rows. A single nonzero column of the new polynomial, viewed as a polynomial in $Y$, accounts for [at most $n$ vertical exceptions](SigmaMovingAll.lean#L790).
2. At every remaining zero, a derivative in $Y$ has that point as a simple root. Choose a prime $p$ between $B^{22}$ and $C_n B^{22}$ avoiding the next derivative. A bounded list of primes suffices by the height bound. Fix this choice, the derivative and both residues. Only a bounded number of output residues can occur per input residue. Newton lifting expresses the output as a polynomial in the input modulo every power of $p$ within each class.
3. Use the [local determinant](SigmaArcAll.lean#L298) on the $40\times2$ monomials in $x,y$ and on the $30\times m$ monomials in $y,x$, with $m=2,3,4$ in the three boxes. The resulting [two relations](SigmaMovingAll.lean#L131) have widths two in $y$ and $m$ in $x$. Their determinant estimates use $p\ge B^{22}$.
4. If arbitrarily large scales had classes of size at least $\sqrt B$, use the [field of small lists](ARC.md) on such a sequence of classes. Lifting makes the input projection injective. In this field the first relation makes $y$ polynomial in the transcendental $x$, and the second bounds its degree by $m-1$. [Representing the coefficients](SigmaMovingAll.lean#L23) on small lists would be impossible if every such rational graph had only a bounded number of sample points. This proves the [class bound](SigmaMovingAll.lean#L69) under that restriction.
5. Remove the polynomial branches of degree below $m$ of the new equation. There are at most $n$ by counting roots over $\mathbb Q[X]$. Any other graph of that degree meets the sample in [at most $n+mn$ points](SigmaMovingAll.lean#L899). The [sum over all classes](SigmaMovingAll.lean#L454) is at most $C_n B^{22}\sqrt B\le B^{23}$ for large $B$.

## Reproduction

Only Mathlib and this folder's SigmaArcAll are required. The [standalone checker](check-moving.py) verifies source hashes, builds both files in a new temporary directory, checks all 331 and 48 axiom reports, then invokes Lean's kernel checker on each module.

~~~sh
python3 check-moving.py --lean /path/to/toolchain/bin/lean --mathlib /path/to/built/mathlib
~~~

Add `--packages /path/to/project/.lake/packages` when the packages are separate. See the records for [Lean 4.33.1](checks/moving-4.33.1.log) and [Lean 4.34.1](checks/moving-4.34.1.log), and the separate [full research replay](checks/replay-moving.log).
