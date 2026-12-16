# Six consecutive base differences

A prime chain of length $m$ has distinct primes $a_i,q_i$ at each index $0\le i\le m$, both above $N$, with $a_i\equiv 1\bmod 12$ and $q_i\equiv 2\bmod 3$. Write $X_i=a_iq_i^2$. Assume $X_i\le N^5$ and $X_{i+1}+1=(a_i+1)(q_i^2+q_i+1)$ for $0\le i<m$, and also $X_m\le N^5$. No distinctness across indices is required.

## What a fixed word determines

For all sufficiently large $N$, prescribe arbitrary signed offsets $H_i$ and require $q_i=q_0+H_i$ for $0\le i\le 6$. Among **all** prime chains of length six with these offsets,

* [at most $N^{95/96}$ starting pairs](SigmaPinnedRecords.lean) $(q_0,a_0)$ occur,
* the same bound holds for the [first signed difference](SigmaPinnedWindows.lean) $(q_1-q_0,a_1-a_0)$.

The threshold is independent of the offsets. Partial sums turn any word of six consecutive differences into offsets. The second statement is the first hypothesis of [PR 301474](https://github.com/lefttosolve2/open-math-agents/pull/301474). The separate estimate for collections with pairwise disjoint words remains open.

## Shared affine lines

The [intermediate theorem](SigmaPivotsIntegral.lean) concerns only three steps. Take any two points in $\{1,\ldots,N^6\}^4$ with unequal first coordinates. If $(q_0,q_1,q_2,q_3)$ belongs to their affine line, then $(q_0,a_0)$ lies on a single nonzero integral plane curve of absolutely bounded bidegree. The curve may depend on the points and on $N$. The degree bound and lower threshold for $N$ are uniform.

Here are the main steps of the proof.

1. In the absence of a bounded relation, [avoid a finite list of polynomials](SigmaPivotsAvoid.lean) simultaneously. [Multiple copies](SigmaPivotsCopies.lean) over the same parameters make the pairs $(q_0,a_0)$ algebraically independent over the anchors in an ultraproduct. An independent subset of the anchor coordinates suffices.
2. The [affine equations](SigmaPivotsPins.lean) make each later base algebraic over the anchors and the initial base. With those variables held fixed, [differentiation](SigmaPivotsTriple.lean) gives
$$
\frac{\partial a_3}{\partial a_0}=
 \frac{\prod_{i=0}^2(q_i^2+q_i+1)}{(q_1q_2q_3)^2}.
$$
The numerator and denominator are [coprime](SigmaPivotsArithmetic.lean). Each $q_j$ is a prime congruent to $2$ modulo $3$, so it cannot divide a factor in the numerator.
3. At each finite place and for each copy, [choose the output cofactor](SigmaPivotsSwitch.lean) in place of the input cofactor when the derivative has a pole. The Jacobian for the simultaneous choices factors. The denominator recovered on this copy is at least $N a_0q_0$ because $a_0q_0^2\le N^5$ and all bases exceed $N$. After paying for the initial pair, the logarithmic gain is at least $\log N$. There are only eight shared coordinates of size at most $N^6$. Using $6s+1$ copies for $s\le8$ independent anchor coordinates makes the [total gain](SigmaPivotsTotal.lean) contradict the [arithmetic Jacobian estimate](SigmaPivotsContradiction.lean). This part uses OAI.
4. The [uniform relation](SigmaPivotsEquation.lean) gives the stated curve after [clearing coefficients](SigmaPivotsIntegral.lean).

## Counting the starts

Use three overlapping blocks beginning at positions $0,1,2$. Within each block the fixed offsets put every base tuple on one affine line. Two positive translates give bounded anchors when a chain exists. Thus [three curves suffice](SigmaPinnedCurves.lean) to mark the first three states.

The [rigid path theorem](SigmaRigidPathsAll.lean) with $K=4$ and $h=5$ supplies an exceptional set $J$ of pairs and a list $L$ of polynomial paths, with $|J|^{48}\le N^{47}$ and $|L|^{15}\le N$. Each path allows [at most two initial bases](SigmaPinnedFew.lean) under the given offsets. Indeed a nonidentical displacement gives a nonzero polynomial of degree at most two. If every displacement is an identity, [normalizing the first parameter](SigmaPinnedAlign.lean) and applying [four-step rigidity](OFFSET.md) gives [a contradiction](SigmaPinnedConflict.lean). The odd bases make each displacement even.

The [union bound](SigmaPinnedUnion.lean) gives at most $3(|J|+2|L|)$ first bases, which is [at most $N^{95/96}$ eventually](SigmaPinnedBases.lean). Specifying the first base also fixes the next two. The [two-step uniqueness argument](SigmaPinnedDetermine.lean) recovers the starting cofactor, so the same bound applies to any function of the first transition.

The full check uses Lean 4.34.1, Mathlib and OAI. See [reproduction instructions](README.md) and the [kernel replay log](checks/replay-pinned.log).
