# The first failure of a recurrence

Work along an ultrafilter with $N\to\infty$. Take [prime chains](SigmaRewindSeries.lean) with $8M+8$ transitions, where $M/\log N\to\infty$ and $M=N^{o(1)}$. Assume $X_i=a_i q_i^2\le N^{4+o(1)}$ uniformly and that for each family of lists of size $O(N^{1-\delta})$, $\delta>0$, eventually **every** $X_i$ avoids the list at $N$. Write $F$ for the field of bounded logarithmic height table constants and $K$ for the corresponding field without the height restriction, as in [MATCH](MATCH.md).

[**SigmaRewind.dependent**](SigmaRewindDependent.lean) proves that at any sample-dependent position $M\le p\le 4M$ the triple $a_p,q_p,q_{p+1}$ is algebraically dependent over $F$. In particular, at any $2M\le p\le3M$ this holds at [every fixed integer offset](SigmaRewindInterior.lean) from $p$. The dependence may vary with the offset. The two cases of transcendence degree one and two remain.

## Recovering the initial coordinates

First suppose every fixed translate of a position $M\le p\le5M$ has an independent triple. By [MATCH](MATCH.md) there is a common recurrence with coefficients in $F$ and order $d+1$ valid at every fixed nonnegative offset. Read representatives of its coefficients on each sample. By the [logarithmic length bound](SigmaRewindLog.lean), the recurrence must fail before offset $M$. The [first bad offset](SigmaRewindOrigin.lean) $b$ tends to infinity. At $p+b$ the recurrence holds at every fixed negative offset and fails at zero. Thus the extension theorem in MATCH implies dependence of some triple in this translated track.

Triple independence propagates forward. So all preceding triples are dependent. Whenever the triple is dependent, [the next pair is algebraic over the current pair](SigmaMarks2Contain.lean). This also covers dependent pairs. Indeed, [pair independence propagates backward](SigmaMarks2Backward.lean), and the state is transcendental by broadness. Consequently we can take a fixed negative offset $v$ such that $d+1$ consecutive pairs starting at $p+b+v$ lie in the relative algebraic closure over $K$ of a single pair.

The recurrence need not be invertible. The kernels of powers of its companion matrix [stabilize by the dimension](SigmaRewindKernels.lean), which gives a [linear recovery formula](SigmaRewindRecover.lean) for the two coordinates at $p+d+1$ and the next base. Its coefficients belong to $K$ since they depend only on the recurrence and a [listed length](SigmaRewindLengths.lean) bounded by $M$. Those three coordinates are independent over $K$ by the height argument of MATCH. [Three independent elements cannot belong to that field of transcendence degree at most two](SigmaRewindImpossible.lean).

## Passing from one triple to an entire track

Suppose just the triple at $p$ is independent. All nonnegative translates are independent over $K$ and algebraic over the original triple over $F$. [A single label budget](SigmaShortRankGeneric.lean) preserves their independence. Choose an [ultrafilter](SigmaStackSamples.lean) on pairs of shifts and samples that contains all properties holding for each sufficiently large shift on an ultrafilter-large set of samples. By [independence under this construction](SigmaStackIndependent.lean), the [shifted series](SigmaRewindStack.lean) now has independent triples at every fixed signed offset. This contradicts the previous paragraph.

There is also a [two-variable recurrence result](SigmaTrack2Equations.lean) conditional on independent pairs, dependent triples, and a fixed finite list of nonzero polynomial equations covering the triples over $K$. A [uniform rigidity bound](SigmaTrack2Uniform.lean) is obtained by applying [BORDER](BORDER.md) after varying the positions.

See [reproduction](README.md) and the [kernel replay log](checks/replay-quintic.log).
