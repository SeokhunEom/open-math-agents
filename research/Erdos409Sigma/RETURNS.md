# Returns to a prescribed prime

Consider any finite run with primes $q_i,a_i>N$, $X_i=a_iq_i^2\le N^5$, and

$$X_{i+1}+1=(a_i+1)(q_i^2+q_i+1).$$

There is no restriction on the length of the run or on the residues of the primes. Equal primes within a row are allowed. All thresholds are independent of the coefficients of the moving equations and of the run.

## Result

Put $d=100320$ and $e=32d=3210240$. For all sufficiently large $N$ and all natural numbers $p,q,s$, the number of indices satisfying

$$a_i=p\qquad\text{or}\qquad q_i=q,\quad s\le a_i\le s+N^2$$

is at most $N^{1-1/e}$. See [returns](SigmaReturnsAll.lean#L723). In the first condition the full range of $q_i$ is covered. In the second, $s$ may be chosen after seeing the run.

More generally, fix a bound $n$ on the degree in each variable. Take a family $D$ of at most $N^{1/(8d)}$ nonzero integer plane equations of degree less than $n$ in each variable. Assign any nonnegative integer $s(q)$ to each base $q$. The [combined count](SigmaReturnsAll.lean#L695) has the same upper bound $N^{1-1/e}$ for indices covered by any of the following rules.

* A single visit to a member of $D$ with $a_i\le q_i$.
* A single visit with $q_i<a_i$ where at least one witnessing equation remains nonzero as a polynomial in $a$ after setting $q=q_i$.
* A single visit with $s(q_i)\le a_i\le s(q_i)+N^2$.
* Three successive visits beginning at $i$, possibly to different members of $D$, with $q_{i+1},q_{i+2}\equiv2\bmod 3$.

Thus the only single visits left out are on full vertical fibres with the larger cofactor outside its designated interval. The bound does not show that every long run must meet any given family of curves. The original termination problem remains open.

## A polynomial law for two transitions

Fix a common starting prime $p$ in either position. Write $t$ for the other prime and $(y,b),(z,c)$ for the next two rows. Initially assume the first two rows have distinct coordinates and $y$ differs from the first cofactor. If $p$ is the initial cofactor, take $p\le t$. This last condition gives $3p\le y^2$ for large $N$, so [the derivative in the free base direction](SigmaTwoDirectionsAll.lean#L56) is a unit modulo $y$.

Choose $k+1$ samples, with $t_0<t_j$ for $j>0$. The other samples can repeat. The [rank argument](SigmaTwoDirectionsAll.lean#L792) uses the common prime, the varying entries and the first successor bases as generators. Each transition earns its next squared prime in the logarithmic Jacobian estimate. At infinity, [replacing inputs by differences](SigmaParallelGapsAll.lean#L34) from earlier inputs gives a triangular change of variables. Subtract $t_0$ from $t_j$ for $j>0$. The [sufficient inequality](SigmaArmsAll.lean#L202) becomes

$$N p t_0\prod_{j=1}^k (t_j-t_0)\le \prod_{j=0}^k y_j z_j.$$

It holds when $B^k\ge N^{11}$ and $B(t_j-t_0)\le y_j z_j$ for $j>0$. A loss of algebraic independence for the generators transfers to the equally long tuple $p,(y_j,b_j)_{0\le j\le k}$ via the [span of logarithmic differentials](SigmaObserverAll.lean#L24). The [uniform version](SigmaObserverAll.lean#L118) gives one nonzero rational polynomial law in those entries for all sufficiently large scales. The law depends on $k$ and the orientation.

## Three curves suffice in each short interval

[Clear denominators](SigmaGridCurveAll.lean#L13). For all sufficiently large $p$ the law stays nonzero after specializing the common parameter. Start with any tuple of pairs where it is nonzero. Varying only pair zero defines a nonzero bounded degree curve. If some sample misses it, choose the least such $t_0$ and insert the corresponding pair. All earlier samples already lie on the first curve. A vertical line covers the chosen sample.

If no single bounded degree curve contains every later sample, [replace each remaining pair](SigmaGridCurveAll.lean#L281) in turn, keeping the law nonzero by avoiding the curve defined by that slice. The resulting tuple contradicts the law. This proves the [three-curve bound](SigmaGridCurveAll.lean#L340). Splitting an interval of width $M$ into $B$ parts gives [at most $3B$ curves](SigmaArmsAll.lean#L353) when $M\le yz$ throughout. In particular $M=N^2$ works for every sample.

## From the next pair back to the visiting time

Take $k=22d$ and $B=\lfloor N^{1/(2d)}\rfloor+1$. Then $(3B)^d\le N$ for large $N$. Apply the [whole-run estimate](FIBRES.md) to the resulting curves at the next time. This handles the samples except for a short list of possible minima of $(y,b)$.

For each exceptional minimum and fixed initial prime, [count the starting pairs](SigmaReturnsAll.lean#L44). Three orientations use the conic or congruence estimates in the [three-minimum argument](MINLINK.md). When both bases are fixed, the transition determines $a_i$ modulo $y^2$, since $y$ is coprime to $q_i^2+q_i+1$. There is at most one such value in an interval of width $N^2<y^2$. The state increases strictly, so these bounds also count indices. The [single-prime estimate](SigmaReturnsAll.lean#L317) and the [list estimate](SigmaReturnsAll.lean#L399) then control exceptional minima at the original time in the moving curve theorem.

The next squared base [cannot equal the first cofactor](SigmaReturnsAll.lean#L547). Indeed if $y=a_i$, abbreviate $q=q_i$ and $a=a_i$. The transition gives $a\mid q(q+1)$ and $a^2\mid q(q+1)+a$. The case $a=q$ forces $a\mid2$. Otherwise $a\mid q+1$ and subtraction from $(q+1)^2$ gives $q+1\equiv a\bmod a^2$. Both lie below $a^2$, contradicting parity. Diagonal visits, their predecessors and the final two indices are [counted separately](SigmaReturnsAll.lean#L695).

## Verification

The [standalone checker](check-returns.py) includes the ordered grid argument among 25 Mathlib modules for [Lean 4.33.1](checks/returns-4.33.1.log) and [4.34.1](checks/returns-4.34.1.log). The [full replay](checks/replay-returns.log) includes 916 OAI modules and 86 applications. See [reproduction instructions](README.md#reproduction).
