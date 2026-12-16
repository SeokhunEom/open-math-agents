# A quadratic obstruction from both primes

Write $(a,q)$ and $(b,r)$ for the first two pairs in the [two-transition region](PLACE.md). That is, impose the quintic bound at all three positions and require
$$a^3\le N^5,\qquad q^3\le N^5,\qquad(ab)^3\le N^{10}.$$

* [**SigmaBothPlaces.equations**](SigmaBothPlacesEquations.lean) treats equations $F_0(a,q)+rF_1(a,q)+r^2F_2(a,q)=0$. Fix any bound on the individual degrees of the three rational polynomials, which cannot all be zero. There is a positive integer $k$ such that for every sufficiently large $N$ and every list of at most $N^{1/k}$ such equations, at most $N^{k/(k+1)}$ starting pairs satisfy any one of them. The coefficients can vary with the level and have unrestricted size. This includes common zeros of all three coefficient polynomials.
* [**SigmaBothPlaces.residues**](SigmaBothPlacesCongruences.lean) gives the same kind of bound for $b\mid P(q)$ with a nonzero integer polynomial of fixed degree bound and coefficients bounded in absolute value by $N^h$ for fixed $h$. Here $k$ can also depend on $h$. The [earlier result](PLACE.md) treats the other output prime $r$.

## Three coefficients, three reductions

Work at a [broad sample](TABLES.md) with bounded-height table field $C$. Put $\Phi(q)=q^2+q+1$ and $T=(a+1)\Phi(q)-1=br^2$. Write $[x,y]$ for the Jacobian in $a,q$ multiplied by $r$. We have
$$r[b,q]+2b[r,q]=\Phi(q).$$
The two brackets are integral at both primes. Since $\Phi(q)$ is a unit at each of them, $[b,q]$ is a [unit at $b$](SigmaBothPlacesUnit.lean), just as $[r,q]$ is a unit at $r$. The [tangent derivation](SigmaBothPlacesTangent.lean) $[b,-]$ preserves divisibility by $b$ on algebraic elements of the table denominator ring. Applying it successively to a polynomial vanishing at the residue of $q$ gives a contradiction at its last nonzero derivative. Thus the field $C(q)$ [embeds into the residue field](SigmaBothPlacesAvoid.lean) at $b$ as well as at $r$.

Consider a relation $U(T)+rV(T)+r^2W(T)=0$ with $U,V,W\in C(q)[T]$. Reducing at $r$ gives $U(0)=0$. Now $T$ contains two factors of $r$, so dividing the relation by $r$ and reducing again gives $V(0)=0$. Finally, reducing the original relation at $b$ gives $W(0)=0$ since $r$ is a unit there. Hence [every coefficient polynomial](SigmaBothPlacesStrip.lean) is divisible by $T$. [Descent](SigmaBothPlacesLeading.lean) and clearing denominators in $C(a,q)=C(q,T)$ [exclude a quadratic equation](SigmaBothPlacesQuadratic.lean) for $r$. Transporting [linear independence](SigmaBothPlacesRow.lean) to the full table field gives the finite estimate.

This result also supplies the factor of three in the [reverse prediction theorem](REVERSE.md). See [reproduction instructions](README.md) and [kernel replay log](checks/replay-reverse.log).
