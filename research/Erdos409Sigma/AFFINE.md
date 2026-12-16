# Lifting affine relations between the square bases

Use the same [prime transitions](OFFSET.md) with $K$ steps. Fix $8\le R$ with $R^{2048}\le N$. Suppose each consecutive pair of bases satisfies
$$d_i q_{i+1}=u_i q_i+v_i,\qquad u_i d_i\ne0,\qquad \max(|u_i|,|v_i|,|d_i|)\le R.$$
All coefficients are integers. The slopes $u_i/d_i$ may be negative and the triples need not be primitive. Let $S$ be a set containing the slopes at $0<i$ with $i+4<K$.

* [**Quintic.length**](SigmaAffinePrime.lean) gives $K\le 2|S|^2+6$ if $R^{600}a_i\le q_i^3$ for at least one $i\le K-2$.
* [**Quintic.ceiling**](SigmaAffineCeiling.lean) gives a necessary condition when $K>2|S|^2+6$. At **every** $i\le K-2$,
$$ a_iq_i^2>N^5/R^{600},\qquad q_i<R^{120}N. $$
The [lifted charts](SigmaAffineLength.lean) then all have degree three.
* The [bound without a prescribed list](SigmaAffineFinite.lean) is $2(2R+1)^4+6$ under the same one-sample margin. For translations the stronger [four-gap theorem](OFFSET.md) removes this margin altogether.

These are restrictions on special paths. General chains may have no small affine links.

## The two-step interpolation

For consecutive bases $q,r,s$ write $dr=uq+v$, $es=lr+b$. Put
$$D=de,\quad Y=e(uX+v),\quad Z=l(uX+v)+db,\quad H=X^2+X+1,\quad G=Y^2+DY+D^2.$$
If the first and last cofactors are $a,c$, the equations imply $T(q)a+U(q)=V(q)c$ with
$$T=D^2HG,\quad U=D^2(H-1)G+Y^2(G-D^2),\quad V=Y^2Z^2.$$

The [pencil lemma](SigmaAffinePencil.lean) gives two cubics $P,Q$ and a scalar $x$ with $TP+xU=VQ$, with absolute values of coefficients at most $R^{512}$ and nonzero joint data. Compare the [eight small evaluations](SigmaAffineTable.lean) of the difference for nine integers in a box. A collision gives a polynomial identity of degree at most seven.

Evaluate at $q$ and [subtract](SigmaAffineValues.lean) the two-step identity. The primes $r,s$ do not divide either of $\Phi(q),\Phi(r)$ because each prime is 2 modulo 3. Cancelling $D^4$ and using coprimality shows that $(rs)^2$ divides $P(q)-xa$. The modulus is at least $q^4/R^{12}$ and the [error is smaller](SigmaAffineExact.lean), so $P(q)=xa$. If $x=0$, both cubics would vanish identically by the [large root test](SigmaAffineRoot.lean), a contradiction. Thus a single pair of transitions suffices to [produce a rational chart](SigmaAffineWitness.lean).

## Adjacent charts

A [cleared defect](SigmaAffineIdentity.lean) vanishes at the actual large sample. Its eight small evaluations are controlled and its degree is at most five. The large root test gives a global [matching identity](SigmaAffineMatching.lean). Each chart is [nonconstant](SigmaAffinePositive.lean) since the cofactor exceeds the coefficient bound. Adjacent charts have [the same degree](SigmaAffineDegrees.lean).

The [margin](SigmaAffineMargin.lean) kills the cubic coefficient at one index. Two consecutive [linear transitions](SigmaAffineExclude.lean) are impossible by the earlier flat-row argument. This leaves a chain of [quadratic charts](SigmaAffineDouble.lean), controlled by the [two-slope theorem](TWIN.md). The first lift uses two steps, explaining the additive two in the final bound. The standalone verification instructions for both arguments are in [OFFSET.md](OFFSET.md).
