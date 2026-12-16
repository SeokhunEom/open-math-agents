# Avoiding arbitrary cubics in three prime coordinates

Write $(a,q),(b,r),(c,z)$ for the first three pairs in a chain of **three** [prime transitions](DOUBLE.md). All four pairs satisfy the usual quintic bound. Assume in addition
$$a^3,q^3,b^3,r^3\le N^5,\qquad (bc)^3\le N^{10}.$$

[**SigmaBranch.cubics**](SigmaBranchCubics.lean) gives an absolute positive integer $d$ such that, for every sufficiently large $N$ and every list of at most $N^{1/d}$ nonzero polynomials $F\in\mathbb Q[A,Q,R]$ of total degree at most three, at most $N^{d/(d+1)}$ starting pairs $(q,a)$ satisfy at least one equation $F(a,q,r)=0$. The coefficients may vary with the level and have no size bound. Chains may merge.

## Two successive reductions at different primes

Work with a broad sample as in [PLACE](PLACE.md). The range assumptions give the residue and differential estimates for both $(a,q,b,r)$ and $(b,r,c,z)$. Write $C$ for the field of bounded-height table entries, $\Phi(Y)=Y^2+Y+1$, and $P,Q$ for the partial derivatives in $a,q$. The equations are
$$br^2+1=(a+1)\Phi(q),\qquad cz^2+1=(b+1)\Phi(r).$$

1. Use the [derivation](SigmaBranchFlow.lean) $D=\Phi(q)Q-(a+1)(2q+1)P$. It fixes $br^2$. With the bracket $[x,y]=r(Px\,Qy-Qx\,Py)$ we have $Dr=r[b,r]$ and $Db=-2b[b,r]$. The identity
$$\Phi(r)[b,r]=z^2[c,r]+2cz[z,r]$$
and [integrality at $z$](SigmaBranchThird.lean) show that [both derivatives vanish modulo $z$](SigmaBranchVanish.lean). Every nonzero polynomial in $r$ over $C$ is a unit there by the second residue estimate.
2. Suppose $b=v(a+1)+u(r)q+w(r)$ with $v\in C$ and $u,w\in C[X]$. Differentiate, then [reduce modulo $z$](SigmaBranchIdentity.lean). This gives
$$u(r)\Phi(q)=v(a+1)(2q+1).$$
Put $B=1-(1+w(r))\Phi(r)$, $U=u(r)\Phi(r)$ and $H=v(\Phi(r)-r^3(r+1))$. Using $(b+1)\Phi(r)=1$ modulo $z$, we get a common root $q$ of $(B-UY)\Phi(Y)-H$ and its derivative. Its [cubic discriminant](SigmaBranchDiscriminant.lean) vanishes there, so it must be the zero polynomial in $r$. But [reducing it modulo $\Phi(r)$](SigmaBranchNonzero.lean) gives $-4vr-3-4v$, which cannot vanish identically. This [excludes the proposed expression for $b$](SigmaBranchObstruction.lean).
3. Consequently $1,a,q,r,b$ are [linearly independent](SigmaBranchAffine.lean) over $C$, using the first residue estimate for the terms without $b$. To recover all cubic monomials, reduce now at **$r$**. For a fixed $n$ take
$$M=\{(a+1)^i q^j:0\le i,j\le n,\ i=0\text{ or }j\le1\}.$$
Modulo $r$ we have $a+1=1/\Phi(q)$. After multiplying by $\Phi(q)^n$ the resulting polynomials in $q$ have [distinct degrees](SigmaBranchDegrees.lean). Since $q$ is transcendental modulo $r$ over $C$, their residues are independent. Applying this [twice](SigmaBranchLayer.lean) shows that
$$M\ \cup\ rM\ \cup\ r^2\{1,a,q,r,b\}$$
is [linearly independent](SigmaBranchCollection.lean), even over the full table field by transport. For $n=3$, the remaining monomial $(a+1)q^2$ is supplied by $r^2b=(a+1)\Phi(q)-1$. The [explicit change of coordinates](SigmaBranchRepresentation.lean) and [evaluation identity](SigmaBranchEvaluation.lean) exclude any cubic on a [broad sample](SigmaBranchAvoid.lean). Compactness gives the stated simultaneous bound.

The argument leaves higher-degree relations open. It does not settle termination. See the [reproduction instructions](README.md) and [kernel replay log](checks/replay-branch.log).
