# Local curve constraints above the cubic range

Fix a level $N$. Use the [prime chains](SigmaSieveAll.lean) of R2.H2.R3.H2. A six-transition chain has seven pairs $(q_j,a_j)$ of distinct primes greater than $N$. They satisfy $q_j\equiv 2\bmod 3$, $a_j\equiv 1\bmod 12$, $x_j=a_j q_j^2\le N^5$ and

$$x_{j+1}+1=(a_j+1)(q_j^2+q_j+1).$$

[**SigmaStripCover.heights**](SigmaStripHeight.lean#L69) supplies absolute integers $d>0$ and $T$. At every $N\ge T$, a single finite set $E$ and a set $V$ of ordered pairs work for **all** such chains with $x_j^d\le N^{3d+1}$ at $0\le j\le 5$.

* $|E|^{100}\le N^{99}$.
* Each first coordinate in $V$ has at most $d$ second coordinates.
* For each strip $m\le x\le m+w$ with $w^d\le N$, at most $d$ vertical lines and a family of nonzero rational polynomials cover $V$ in that strip. A polynomial with degree less than $r$ in each variable costs $r+1$ and the total cost is at most $d$. The polynomials and vertical lines may depend on the strip.
* For some $0\le j\le 3$, either $(q_j,a_j)\in E$, $(q_j,a_j)\in V$ or $(a_j,q_j)\in V$.

These are constraints on **positions**. A bound for the number of points on the local curves would be a further step. The difference-pair target over the full quintic range and R2.H2 remain open.

## Why a narrow strip helps

The [logarithmic improvement](LOGGROWTH.md) uses the prime count to find many pairs sharing a coordinate. This proof also allows the shared coordinate to vary over a short interval. First allow both coordinates up to $B(N)N$, where the positive multiplier [satisfies](SigmaTwoPartialsAll.lean#L146) $\log B(N)=o(\log N)$.

Take a sample that evades all covers of the stated shape, with no fixed bound on their complexity. The [ideal of covered samples](SigmaStripIdeal.lean) is closed under finite unions. We can therefore choose an ultrafilter that avoids it. In each of the first four positions and in each orientation, every large set of indices has either arbitrarily many points sharing a coordinate or [points in narrow strips](SigmaStripSelect.lean#L57) escaping bounded families of curves. Otherwise the fibre bound and the local curves together cover a large set.

In the second case, work with several points in one strip. [Tests on their monomials](SigmaStripLabels.lean#L77) allow a new pair to be algebraically independent over the preceding labels. The difference between its first coordinate and an earlier one has logarithmic height negligible compared with $\log N$.

* If the next square base is algebraic over the starting pair, [account for the change of Jacobian](SigmaStripEliminate.lean#L51) over arbitrarily many such points. A positive excess per new point would eventually outweigh the fixed initial cost and contradict the [relative volume bound](SigmaStripBudget.lean#L72). This recovers the two partial derivative bounds in the plane.
* In the independent case, attach the small coordinate differences and one further variable per pair. Intersecting the extensions gives the [normalized derivative](SigmaStripDirection.lean#L31) in the direction of the second coordinate.

[Combining the two orientations](SigmaStripAxes.lean#L67) recovers the hypotheses of the [four-frame contradiction](SigmaStripFrames.lean#L218). Hence [one common cover](SigmaStripAllChains.lean) works eventually for each multiplier $B$. A [diagonal argument](SigmaStripUniform.lean#L58) now gives an exponent $e>0$ working uniformly for all integer multipliers $b$ with $b^e\le N$. The [last conversion](SigmaStripHeight.lean#L30) uses $d=2e$ and absorbs a fixed factor in the exceptional count by increasing $T$.

The supplementary [replay log](checks/replay-strip.log) covers the 916 pinned OAI modules and 177 applications. This check uses Lean 4.34.1. The official Left to Solve proofs use a separate environment.
