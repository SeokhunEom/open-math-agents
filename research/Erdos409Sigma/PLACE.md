# No short list of rational rules for the second square base

Write $(a,q),(b,r),(c,z)$ for three successive pairs. Use two [prime transitions](DOUBLE.md) with every state at most $N^5$. The extra [range assumptions](SigmaPlaceRegion.lean) are
$$a^3\le N^5,\qquad q^3\le N^5,\qquad (ab)^3\le N^{10}.$$
For example it suffices that $a,q,b\le N^{5/3}$. The two estimates below count all initial pairs, allowing chains that merge. They do not require a common orbit.

## Uniform estimates

1. [**SigmaPlace.equations**](SigmaPlaceEquations.lean). Fix an integer $d\ge0$. There is a positive integer $k$ such that for every sufficiently large $N$ and every list of at most $N^{1/k}$ equations
$$rF(a,q)+G(a,q)=0,$$
the number of starting pairs $(q,a)$ satisfying at least one equation is at most $N^{k/(k+1)}$. Here $F,G\in\mathbb Q[A,Q]$ have individual degrees at most $d$ and are not both the zero polynomial. Coefficient size is unrestricted. The count includes common zeros of $F,G$.
2. [**SigmaPlace.residues**](SigmaPlaceResidues.lean). Fix nonnegative integers $d,h$. The same type of bound, with $k$ allowed to depend on $d,h$, holds for lists of congruences
$$r\mid P(q)$$
where $0\ne P\in\mathbb Z[X]$ has degree at most $d$ and coefficients of absolute value at most $N^h$.

The lists, including their coefficients, may vary with the level. The [definition of the simultaneous estimate](SigmaPlaceSparse.lean) uses a single exceptional set per list. These conclusions concern the **second** square base $r$. Under stronger hypotheses [a small list of rules](SHARP.md) recovers the **third** square base $z$ from $a,q,r$. Neither result controls all possible algebraic relations in $a,q,r$.

## The residue argument

Work along an ultrafilter, with $N$ tending to infinity and a [broad](TABLES.md) starting pair. Denote the table constant field by $C$. Write $\Phi(q)=q^2+q+1$. The [range assumptions](SigmaPlaceSetup.lean) give independence of $a,q$ over the unlabelled table field and algebraicity of $r$ over $C(a,q)$. Use the [Jacobian](SHARP.md) $[x,y]=r(Px\,Qy-Qx\,Py)$ for the partials in $a,q$.

* Let $R$ be the [ring](SigmaPlaceRing.lean) of rational sequences with reduced denominators coprime to $r$ on a set in the ultrafilter. For elements $x,y$ algebraic over $C(a,q)$ with subpower denominators, $[x,y]\in R$. Indeed the [denominator estimate](SigmaPlaceWindow.lean) uses $aq/r\le N^{5/3}$.
* Put $D=[r,-]$. Differentiation of $br^2+1=(a+1)\Phi(q)$ gives
$$r[b,q]+2bDq=\Phi(q).$$
Thus $Dq$ is a [unit](SigmaPlaceUnit.lean) of $R$. In particular $r$ is not a subpower table entry. Every polynomially bounded denominator from a subpower list is coprime to $r$ on a set in the ultrafilter, by the divisor bound. This embeds $C$ into $R$. [Clearing such a denominator](SigmaPlaceClearing.lean) by a constant shows $Dx\in R$ for every $x$ algebraic over $C(a,q)$ with such a denominator.
* Suppose $P\in C[X]$ and $P(q)/r\in R$. Division by $r$ then [removes a numerator factor](SigmaPlaceFall.lean) unless $P(q)=0$. In particular $D(P(q)/r)\in R$. Since $Dr=0$ and $Dq$ is a unit, [the same divisibility](SigmaPlaceStable.lean) holds for $P'(q)$. Iteration gives a contradiction for every nonzero polynomial. Thus [every element of $C(q)$](SigmaPlaceAvoid.lean) belongs to $R$.

## Even orders

The element $T=(a+1)\Phi(q)-1=br^2$ has order two at $r$, since $b$ is a distinct prime. Every nonzero polynomial in $T$ over $C(q)$ is a [unit times an even power](SigmaPlaceEven.lean) of $r$. Factor off the lowest power of the variable, then reduce the remaining polynomial to its nonzero constant term. [Uniqueness of order](SigmaPlaceOrders.lean) rules out $r$ as a quotient of two such evaluations. In particular
$$r\notin C(q,T)=C(a,q).$$

This [exclusion](SigmaPlaceRamified.lean) gives linear independence over $C$ of the monomials in $a,q$ together with their multiples by $r$. [Transport](SigmaTablesTransport.lean) gives the [same independence](SigmaPlaceFamily.lean) over the full table field, so the coefficients in the first estimate can be arbitrarily large. For the second estimate, [polynomially bounded coefficients](SigmaPlaceCoefficients.lean) in subpower lists already belong to $C$.

Finally, if no uniform power saving holds, at each level choose an [offending list](SigmaPlaceSelect.lean) for the largest failing exponent up to that level. [Compactness](SigmaPlaceSavings.lean) produces a broad sample satisfying a relation from a subpower list, contradicting the respective exclusion.

See [reproduction instructions](README.md) and the [kernel replay log](checks/replay-place.log).
