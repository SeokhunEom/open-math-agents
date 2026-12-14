# A fixed relation on four consecutive prime coordinates

## Statement

Fix a positive integer $C$. A [chain](SigmaSieveAll.lean#L1614) at level $N$ has successive pairs of distinct primes $(q_i,a_i)$ above $N$, with $a_i\equiv1\bmod12$, $q_i\equiv2\bmod3$ and $a_iq_i^2\le N^5$. Write $\Phi(T)=T^2+T+1$. Consecutive states satisfy

$$a_{i+1}q_{i+1}^2+1=(a_i+1)\Phi(q_i).$$

There is a single **nonzero** $P\in\mathbb Q[Q,A,R,Z]$ such that for every sufficiently large $N$ and every such chain,

$$P(q_i,a_i,q_{i+1},q_{i+2})=0$$

whenever three transitions from $i$ are available and the four displayed arguments are at most $CN$. The [theorem](SigmaFourRelationAll.lean#L158) applies at every eligible position. In Lean the variable indices are the three left indices in order, then the unique right index.

The [preceding result](TRIPLEDENSITY.md) gives $o(N)$ positions on each fixed surface in the first three variables with a bound also on $a_{i+1}$. Taken together they confine any linear number of such positions to the part of a fixed hypersurface where the fourth coordinate is algebraic of bounded degree over the first three. Neither theorem provides an effective degree bound or excludes this last case.

## Three coordinates with a balanced height estimate

Write $(q,a),(r,b),(z,c),(v,f)$ for four successive pairs. Work in an ultraproduct of rational numbers along $N\to\infty$. Suppose $q,a,r$ are algebraically independent over $\mathbb Q$. The relative algebraic closure $K$ of $\mathbb Q(q,a,r)$ contains $b$ and $Z=cz^2$, since

$$ br^2=(a+1)\Phi(q)-1,\qquad Z=(b+1)\Phi(r)-1.$$

Call an element regular when its denominator is $N^{o(1)}$. A regular element has [grade](SigmaVolumeTestAll.lean#L294) at most $m$ when its logarithmic height is at most $m\log N+o(\log N)$. For any three regular elements $s,t,w$ of $K$, the [normalized Jacobian](SigmaVolumeModelAll.lean#L299)

$$r^2 z\det\frac{\partial(s,t,w)}{\partial(q,a,r)}$$

is regular and has grade at most the sum of the input grades. Initially the multiplier can lie outside $K$.

The proof uses [three choices of logarithmic coordinates](SigmaTripleChartsAll.lean#L86). In each case the entry on the right is the determinant in logarithmic coordinates multiplied by $r^2z$.

| Coordinates | Scaled determinant |
|---|---|
| $(q,a,r)$ | $rz/(qa)$ |
| $(q,b,r)$ | $z\Phi(q)/(qbr)$ |
| $(q,Z,r)$ | $\Phi(q)\Phi(r)/(qrcz)$ |

At finite places away from $r,z$ use the first row. The denominator accounts for every prime in the support. At $r$ use the second row, since $r$ divides neither $z$ nor $\Phi(q)$. At $z$ use the third row, since a prime congruent to $2$ modulo $3$ cannot divide $\Phi(q)\Phi(r)$. At infinity the loss for the first row is at most $2\log C$. These [local comparisons](SigmaTripleChartsAll.lean#L174) apply simultaneously with any additional test triple. The [height calculation](SigmaVolumeTestAll.lean#L320) and the OAI relative Jacobian bound give the estimate.

## Why a fourth independent prime is impossible

If $z$ were transcendental over $K$, adjoin it as a fourth coordinate and take $\delta z=1$ with $\delta$ zero on $K$. For a fourth logarithmic coordinate $y$ algebraic over $K(z)$, the determinant factors as the three-coordinate determinant times $\delta y/y$. The [relative bound](SigmaRelativeBudgetAll.lean#L290) removes the first three coordinates using the price comparisons. Thus if a multiplier $g$ and a finite family of fourth coordinates cover the local support costs with bounded loss at infinity, then [the grade of $g$ is at most one](SigmaRelativeBudgetAll.lean#L380).

Here $cz^2$ lies in $K$ and $(c+1)\Phi(z)-1=fv^2$. Apply the [one-variable local calculation](SigmaFourthAxisAll.lean#L27) with multiplier $zv$. It includes the auxiliary coordinates for critical points of the transition inherited from the rank estimate. Both $z,v>N$, so $zv$ cannot have grade at most one. This proves [algebraicity of $z$ and $c$](SigmaFourthAxisAll.lean#L228).

Finally, enumerate the rational polynomials in the four variables. If no uniform relation exists, take examples avoiding the product of the first several nonzero polynomials at increasing levels. In the ultraproduct this gives four independent coordinates, a contradiction. This [selection argument](SigmaFourRelationAll.lean#L101) is uniform in the length and the location in the chain.

See the [combined kernel replay](checks/replay-fourrelation.log) for 916 OAI modules and 116 applications on Lean 4.34.1 and the [reproduction instructions](README.md).
