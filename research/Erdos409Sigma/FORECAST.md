# A common program for the early coordinates

Take the [series of chains](SigmaRewindSeries.lean) from [REWIND](REWIND.md) and assume in addition that $M\ge G(N)$ eventually along the ultrafilter for every function $G$ satisfying $G(n)^d\le n$ for each fixed $d$ and all sufficiently large $n$. Call an offset **early** if it is bounded along the ultrafilter by one such $G(N)$. Take any center $p$ between $2M$ and $5M/2$.

[**SigmaReach.Stage.program**](SigmaReachProgram.lean) supplies finitely many basis entries $Z$, each either one or a coordinate at an early offset from $p$. They are independent over the field of unrestricted table values. A single table value $D$ specifies an infinite sequence of pairs of rational coefficient rows. For each such $G$, on a set in the ultrafilter the equations
$$
(a_{p+j},q_{p+j})=(D_{j,1} Z,D_{j,2} Z)\qquad (0\le j\le G(N))
$$
hold simultaneously, using the sampled representatives of the basis. The set of samples can depend on $G$. A table value can be put on lists of size at most $N^{1/k}$ for each fixed $k$ with success on a set in the ultrafilter. This statement does not bound a single list by one globally subpower function, or guarantee that a program repeats along a chain.

## From one center to a finite space

* The [least length](SigmaRemoveScale.lean) needed for the quartic list estimate is a globally subpower function. [Excluding the graph cases](SigmaRemoveExclude.lean) and using [REWIND](REWIND.md) give [independent pairs and dependent triples](SigmaRemovePlane.lean) at interior positions.
* Let $F$ be the field of table constants of bounded logarithmic height. Let $E$ be the relative algebraic closure of $F(a_p,q_p)$ in the ambient field. The [bounded natural values in $E$](SigmaBankFinite.lean), with bound $N^5$, span a finite-dimensional space over $F$. The proof uses a [common cover](SigmaBankUnion.lean) for a finite tuple of these values and the independence argument of [MATCH](MATCH.md).
* Use the [span](SigmaReachSpan.lean) of the unit and the early pairs belonging to $E$. For each such pair, its [successor](SigmaReachForward.lean) belongs to $E$. Within this span one common precision [rules out every alternative scale](SigmaReachUniform.lean) at an early pair, by [BORDER](BORDER.md) and the shift construction. [Prime factorization](SigmaReachRigid.lean) then fixes the first of two candidate successors meeting the prescribed tests.

## Encoding a transition

A [finite collection of tests](SigmaProbesFinite.lean) suffices to enforce the required height and denominator bounds. The [universal test](SigmaProbesUniversal.lean) quantifies over rational vectors satisfying the box constraints. [Cubic relations](SigmaProbesKernel.lean) among basis entries and a representation of the unit allow [checking the step](SigmaForecastTest.lean) on rational coefficient rows. After passing to the field, [restricted height](SigmaProbesRestrict.lean) puts an admissible combination back into the span over $F$.

The [machine](SigmaForecastMachine.lean) chooses two successors satisfying those predicates and keeps the first. The actual successors give [witnesses](SigmaForecastAdmissible.lean), and [uniqueness](SigmaForecastPredict.lean) identifies the first choice. A [first failure argument](SigmaForecastInduct.lean) yields [simultaneous correctness](SigmaForecastCommon.lean) for a common initialization and a common machine.

See [reproduction](README.md) and the [kernel replay log](checks/replay-quintic.log).
