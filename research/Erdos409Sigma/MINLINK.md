# Fixed relations between consecutive minima

Use the [prime box](STRETCHMIN.md) and put $z_i=\min(q_i,a_i)$, including at the final row. Fix any finite family $\mathcal F$ of bivariate integer polynomials.

The [main theorem](SigmaMinLinkAll.lean#L735) provides constants $k\ge200,C,T$ depending only on $\mathcal F$. For each $N\ge T$ a single finite set $S\subseteq\mathbb Z^2$ satisfies

$$|S|^{12}\le C N^{11},\qquad |S|^{13}\le N^{12}.$$

Take any length $L$ and any chain in the box. Suppose [some segment](SigmaMinLinkAll.lean#L710) of $k$ transitions has each adjacent minimum pair $(z_i,z_{i+1})$ on some nonzero member of $\mathcal F$. The polynomial may vary from one edge to the next. Then some signed pair $(q_{i+1}-q_i,a_{i+1}-a_i)$ in the chain lies in $S$.

This condition is on different coordinates from the [fixed-curve theorem](CURVE.md), where the constraint is on $(q_i,a_i)$ at each site. The argument does not show that every sufficiently long chain has the required segment. The general hitting problem stays open.

## Passing to the first pair

Include the curves with their variables exchanged, so that each edge gives a relation in both directions. Consider 200 steps.

* For inputs greater than a fixed threshold, [each nonzero polynomial](SigmaMinLinkAll.lean#L374) has a nonzero specialization in the output variable. Each value of a minimum therefore has boundedly many neighbors. Given a single minimum at any position, the entire list is in a set of bounded size. The [uniform fiber theorem](STRETCHMIN.md) now gives [boundedly many starting pairs](SigmaMinLinkAll.lean#L497).
* Apply the [integral points estimate](SigmaCurveAll.lean#L2342) to adjacent minima in both directions. It provides a finite set of rational polynomial maps and at most $O(N^{11/12})$ exceptional pairs. A segment encountering an exception has a minimum prescribed by an entry of that pair. The preceding paragraph bounds the total number of starting pairs of these segments by $O(N^{11/12})$.
* Otherwise every transition is given in both directions by fixed rational polynomials. An equality $y=f(x)$ on large positive integers [implies](SigmaMinLinkAll.lean#L233) $x\le C_f y$. Indeed clear denominators and use $x\mid d y-d f(0)$. Thus the minima are mutually comparable. The state comparison gives the required comparability of the $q_i$ where $a_i<q_i$.
* By the [equations in the minima](SigmaStretchMinAll.lean#L1586), some member of a fixed finite family gives a polynomial equation in the initial state that stays nonzero after substitution of the minima. On our segment each minimum is a polynomial from a fixed finite list evaluated at $z_0$. Substitute these polynomials, and then $X_0=z_0 W^2$ or $z_0^2 W$, where $W$ is the larger prime. [The composition is nonzero](SigmaMinLinkAll.lean#L111) since it is a composition with a nonconstant polynomial. [Clearing denominators](SigmaMinLinkAll.lean#L52) gives the required [finite family of plane curves](SigmaMinLinkAll.lean#L197).

This proves the [exceptional set bound](SigmaMinLinkAll.lean#L604). Apply it on overlapping blocks. Either the linked segment meets this exceptional set, or it has a long interval on the resulting plane curves. The [fixed-curve theorem for sites](SigmaCurveAll.lean#L2733) applies there. The [union of both sets of sites](SigmaMinLinkAll.lean#L678) has the same power saving. Each site determines the next pair uniquely by factorization.

## Verification

[SigmaMinLinkAll.lean](SigmaMinLinkAll.lean) imports SigmaStretchMinAll and SigmaCurveAll. See the [reproduction instructions](README.md#reproduction), [35 axiom checks](checks/SigmaMinLinkAll.axioms.txt) and [replay log](checks/replay-minlink.log). The OpenAI Math dependency uses Lean 4.34.1.
