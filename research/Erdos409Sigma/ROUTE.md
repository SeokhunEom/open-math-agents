# Prime-pair chains inside any polynomial bound

For any fixed positive integer $D$, there exists $T$ such that for all $n\ge T$ there is **no** sequence of $n+1$ pairs $(a_i,q_i)$ of distinct primes satisfying

$$
 q_i\equiv2\pmod 3,\qquad a_i q_i^2\le n^D,\qquad
 a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1).
$$

The last relation is required for $0\le i<n$. Each pair has distinct entries. A prime may reappear at other positions. The theorem needs no lower bound on the primes. See [SigmaRoute.length](SigmaRouteLength.lean) and [the definition of Chain](SigmaRouteChain.lean). The length bound is uniform and ineffective. It allows arbitrarily long chains when the box grows fast enough. It leaves fixed-length hitting sets and R2.H2 open.

## Proof

Assume there are examples at arbitrarily large lengths. Choose one chain at each of a strictly increasing sequence of such lengths. Use the [sampling argument](QUINTIC.md) on positions $p$ in the middle of these finite chains.

* Both reciprocal prime sizes are at most the relative increase in one step, by [direct expansion](SigmaRoutePosition.lean). [Packing](SigmaRouteGrid.lean) equal-label intervals shows the total increase to the end of each subpower horizon is [small](SigmaRouteSlow.lean). At the sampled positions this forces both primes above $M=\lfloor n^{5/6}\rfloor$ at every short offset. The start is broad and the [translated chain](SigmaRoutePopulation.lean) admits short positive returns with any small label.
* By [the variable exponent bound](TALL.md), the relative algebraic closure of a field with at most $2D+1$ generators suffices. Indeed $n\le M^2$ eventually, so the state bound is at most $M^{2D}$.
* Next use the larger level $V=n^D$ for the linear algebra and prediction. [Lists and returns](SigmaRouteScale.lean) and [constant fields](SigmaRouteField.lean) are invariant under this change. [Transfer](SigmaRouteWindow.lean) the marked implications to the enlarged level. The minimum prime size is now above $\lfloor V^{1/(2D)}\rfloor$. Choosing a sufficiently small fixed root of $V$ for the denominator bounds allows the [prediction argument](SigmaRoutePredict.lean) to go through.
* A [repeated label](SigmaRoutePattern.lean) forces a bounded-order recurrence at a short stride. Its [explicit length bound](SigmaRouteCeiling.lean) is short, so it fails on some longer short initial segment. This [excludes the sampled family](SigmaRouteIsolation.lean).

## Verification

Use the [replay instructions](README.md#reproduction) with `--target SigmaRouteLength`. The target uses 1871 application modules and 916 OpenAI Math modules. The [record](checks/route.log) covers the additions to the [previous collection](checks/replay-quintic.log). This proof uses Lean 4.34.1 and supplementary libraries.
