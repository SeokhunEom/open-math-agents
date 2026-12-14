# Congruences at the third prime and two normalized derivations

## The counting theorem

Fix a positive integer $C$ and a nonzero polynomial $P\in\mathbb Z[Q,R]$. In a [prime chain](SigmaSieveAll.lean#L1614) at level $N$ write $(q,a),(r,b),(z,c),(v,f)$ for four successive pairs. The coordinates in each pair are distinct primes greater than $N$. Write $\Phi(x)=x^2+x+1$. The first two transitions give

$$br^2+1=(a+1)\Phi(q),\qquad cz^2+1=(b+1)\Phi(r).$$

Count the positions with $q,a,r,b,z\le CN$ and $z\mid P(q,r)$. There must be three transitions from the marked position. The [count is $o(N)$](SigmaResidueCountAll.lean#L180), uniformly in the chain and its length. More precisely, for every fixed natural number $k$, all sufficiently large levels satisfy $k\cdot\mathrm{count}<N$. For example, take $P(Q,R)=Q+R$ or $Q^2-R-1$.

This controls congruences for a fixed polynomial. It gives no power saving, and the exceptional set may depend on the polynomial.

## Proof in the residue field

Use the [positive-density sampling argument](SATURATION.md). Along the resulting ultrafilter the first three coordinates $q,a,r$ are algebraically independent over $\mathbb Q$ by the [three-coordinate theorem](TRIPLEDENSITY.md). The [four-coordinate argument](FOURRELATION.md) puts $b,z,c$ in the relative algebraic closure $K$ of $\mathbb Q(q,a,r)$ in the rational ultraproduct.

Let $R$ be the ring of regular elements, meaning rational sequences whose denominators are $N^{o(1)}$. The prime sequence $z$ generates a [maximal ideal](SigmaPrimeResidueAll.lean#L144) of $R$. Indeed, lift integer Bézout identities for the reduced numerators when they are coprime to $z$, and divide the numerators otherwise. The inverse of $z$ is outside $R$. The [residue field](SigmaPrimeResidueAll.lean#L212) has characteristic zero because every nonzero rational is a unit.

Write

$$[x,y,w]=r^2z\det\frac{\partial(x,y,w)}{\partial(q,a,r)}.$$

This operation takes regular elements of $K$ to regular elements by the preceding volume estimate. Differentiation of both transitions at fixed $q,r$ gives

$$z[q,c,r]+2c[q,z,r]=\Phi(q)\Phi(r).$$

Both factors on the right are units modulo $z$ since $z\equiv2\bmod 3$. Consequently $[q,z,r]$ has nonzero residue. The contractions $x\mapsto[x,z,r]$ and $x\mapsto[x,q,z]$ both kill $z$. The former kills $r$ and is nonzero on $q$ modulo $z$. The latter kills $q$ and is nonzero on $r$ modulo $z$.

Every rational polynomial relation between the residues of $q,r$ therefore gives [relations for both formal partials](SigmaResidueTestAll.lean#L174). To justify differentiation, a regular element $y\in K$ divisible by $z$ has $y/z\in R\cap K$. Apply the product rule in this ring before passing to residues. In characteristic zero a nonzero relation of least total degree cannot have this property. Thus the two residues are [algebraically independent over the rationals](SigmaPrimeFaceAll.lean#L228). A fixed nonzero congruence contradicts independence, proving the count.

## A second result on the same triple field

Under the two-transition [box conditions](SigmaDirectionsAll.lean#L84), assume $q,a,r$ are algebraically independent over $\mathbb Q$ and that the sample is rich over either coordinate of $(q,a)$ in the sense of [the shared prime argument](SATURATION.md), with both orientations required. There exist two [derivations over the rationals](SigmaDirectionsAll.lean#L245) with

$$Dq=r,\quad Da=0,\qquad Eq=0,\quad Ea=r.$$

Both preserve $K$. For regular elements of $K$ of logarithmic height at most $m\log N+o(\log N)$, their images are regular with the same bound, for every natural number $m$. The derivations may be noncommuting. No value on the independent coordinate $r$ is prescribed.

To construct one direction, hold $q$ fixed and take an anchor and five copies over $q$. Each triple field has the volume estimate. An input $a_j$ transcendental over the anchor can be adjoined with [two further choices of logarithmic coordinate](SigmaAddCoordinateAll.lean#L260), namely $a_j$ and $b_jr_j^2$. This gives the derivative bound on the enlarged field with normalization $r_j$ and puts $r_j,b_j$ in that field. The same argument for fixed $a$ uses the other slope.

Choose two inputs successively independent over the anchor. Differentiation in the first input while fixing the anchor and the second input kills the second triple field as well. The [intersection argument](SigmaIntersectionAll.lean#L214) puts the derivatives of the first triple back in its own field. Finally, algebraic roots in a pullback of a rational ultraproduct [descend to the original ultraproduct](SigmaPullbackAll.lean#L88), and so do the [derivation and height estimates](SigmaPullbackAll.lean#L189).

The two results still allow a generic family of transcendence degree three. The [combined replay](checks/replay-residuecount.log) covers 916 OAI modules and 125 application modules on Lean 4.34.1. See the [reproduction instructions](README.md).
