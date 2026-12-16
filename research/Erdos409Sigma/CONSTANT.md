# A constant number of equations

A single list of **bounded cardinality**, independent of $N$, suffices in each of the results below. The coefficients and exceptional sets can depend on $N$. In each case the exceptional set consists of at most $N^{k/(k+1)}$ starting states for some fixed positive integer $k$ and all sufficiently large $N$. A list works simultaneously on every admissible chain outside that set.

* [Four transitions at full quintic height](SigmaFlatCoverStates.lean). Under the hypotheses of [SAVING](SAVING.md), boundedly many nonzero rational polynomials of bounded individual degree in $(X_0,q_0,q_1,q_2,q_3)$ suffice. This also holds for any fixed length with the strict margin in that result.
* [Three transitions](SigmaFlatCoverSurfaces.lean) in the range of [DEGREE](DEGREE.md). The equations in $(a_0,q_0,q_1)$ can still be chosen irreducible of total degree 4 to 17, with all the same nonsingularity properties.
* [Four transitions](SigmaFlatCoverRules.lean) in the range of [MENUS](MENUS.md). Boundedly many rational rules predict the third base.
* For fixed $m$, [linear spaces of dimension at most 19](SigmaFlatCoverSubspaces.lean) as in [DIMENSION](DIMENSION.md) and [rational plans with at most two failures in reverse](SigmaFlatCoverPrograms.lean) as in [REVERSE](REVERSE.md).

## The finite-dimensional argument

[**SigmaFlatCover.cover**](SigmaFlatCoverCover.lean) is independent of the arithmetic of the chains. Let $V$ be a $D$-dimensional rational vector space. For each $i$ in a finite set $S$ take a linear functional $E_i$ on $V$. Say an equation $x\ne 0$ captures $i$ if $E_i(x)=0$. Suppose every subset $T$ of size at least $B>0$ has an equation capturing more than $|T|/L$ of its members, with $L$ a positive integer.

Write $M=D(2L)^{D+1}$. At most $2^{M+1}$ equations cover $S$ except for fewer than $B(2L)^D$ elements.

1. In any set of size at least $B(2L)^D$, [choose a block](SigmaFlatCoverTrim.lean) of size between $B$ and $B(2L)^D$ in which every equation holds everywhere or on at most a $1/(2L)$ fraction. Start at the upper size. If an equation violates this requirement, restrict to its zeros. Each step strictly increases the dimension of the common kernel, so at most $D$ steps suffice. By hypothesis some nonzero equation holds on the entire block.
2. Collect disjoint blocks. For each subfamily with nonzero common kernel, [choose one witness](SigmaFlatCoverWitness.lean) in that kernel outside zero. Unless we already have the claimed cover, [choose a new block](SigmaFlatCoverMore.lean) avoiding all these equations. The new block is disjoint from its predecessors by the singleton witnesses. Adding it to any subfamily with nonzero common kernel [strictly decreases](SigmaFlatCoverExtend.lean) the kernel dimension. Hence no equation contains more than $D$ whole blocks.
3. Suppose the number of blocks reaches $M+1$. An equation capturing more than a $1/L$ fraction of their union must capture more than a $1/(2L)$ fraction in whole blocks. Those blocks account for at most $DB(2L)^D$ elements. Thus the union has [fewer than](SigmaFlatCoverCount.lean) $MB$ elements, impossible.

For prime chains take the space of polynomials of the specified individual degrees and use [evaluation at each record](SigmaFlatCoverEvaluation.lean). The [concentration estimate](SigmaSavingConcentration.lean) holds on every subset. [Absorb the constant loss](SigmaFlatCoverExponent.lean) into the exponent and [use one representative](SigmaFlatCoverStates.lean) for each starting state. Applying the fixed-equation results gives the other assertions.

The size of a single class and termination remain open. See [reproduction instructions](README.md) and the [kernel replay log](checks/replay-constant.log).
