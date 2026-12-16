# Planes in three consecutive bases

Write $(a,q),(b,r),(c,z)$ for the first three pairs in a chain of [three prime transitions](DOUBLE.md). Keep the quintic bound at all four positions, and assume
$$a,q,b,r,c,z\le N^{10/9}.$$

For every fixed positive integer $n$, [**SigmaAffine.planes**](SigmaAffinePlanes.lean) gives an integer $k>0$ such that for all sufficiently large $N$ and any list of at most $N^{1/k}$ nontrivial rational equations
$$Aq+B+Cr^n+Dz=0,$$
at most $N^{k/(k+1)}$ starting pairs satisfy at least one listed equation. The list may depend on $N$. There is no coefficient size restriction or disjointness hypothesis.

For $n=1$, [**SigmaAffine.gaps**](SigmaAffineGaps.lean) applies the same conclusion to short lists of lines in $(r-q,z-r)$. For example this covers lists of prescribed second differences. It leaves open the problem of covering arbitrary chains with few differences.

## A recovery test

Let $C$ be a field, $\Phi(X)=X^2+X+1$ and $R$ transcendental over $C$. Put $G(R)=-R^3(R+1)/\Phi(R)$. Suppose $A,B\in C[X]$ satisfy
$$A(-1)B(0)\ne B(-1)A(0).$$
Then [**recovery**](SigmaSeparationRecovery.lean) gives $R\in C(G(R),A(R)/B(R))$.

Indeed, divide $\Phi(R)(X^3(X+1)+G(R)\Phi(X))$ by $X-R$. The [quotient](SigmaSeparationFibre.lean) is a cubic and at $R=-1$ it is $X^3$. At the same specialization $A(R)B(X)-B(R)A(X)$ has nonzero constant coefficient. The [resultant](SigmaSeparationResultant.lean), padded to the original degree of the latter polynomial, remains nonzero. Hence these polynomials are coprime at a transcendental $R$. The minimal polynomial over the smaller field then [divides](SigmaSeparationDescent.lean) $X-R$ after extending scalars.

## A logarithmic derivative on a line

Over a field $F$ take $x$ transcendental and $y\ne0$ algebraic over $F(x)$. Let $D$ be a derivation over $F$ with $Dx=f(x)$ and $Dy=g(x)y$, with $f,g$ polynomials and $f$ monic irreducible of positive degree. Then the [first integral](SigmaSeparationInvariant.lean)
$$D\left(\frac{f(x)^i}{y^k f(x)^j}\right)=0$$
exists with $k>0$ and $i,j\ge0$.

Differentiate the minimal polynomial of $y$ over $F(x)$ and subtract $k g(x)$ times the original equation, where $k$ is its degree. The [constant coefficient](SigmaSeparationRational.lean) $p(x)/q(x)$ is nonzero and satisfies $f(p'q-pq')=kgpq$. Remove all powers of $f$ from $p,q$, with exponents $i,j$. For the remaining factors $u,v$, this forces $uv\mid u'v-uv'$, by primality of $f$. A [degree comparison](SigmaSeparationCancellation.lean) gives zero. Thus $kg+jf'=if'$ as [required](SigmaSeparationInteger.lean).

## Application to the three bases

Use the [table and differential setup](RECOVER.md) with $H=br^2$, commuting $D,E$ and $Dr=Srz$ for $S$ in the constant field $C$. On a broad sample put $W=Er/r$. We work in the relative algebraic closure of $C(a,q)$.

1. At the prime $z$, the residues of the field algebraic over $C(H)$ which are represented on $C(r)$ form a [subfield](SigmaAffineImages.lean) of $C(r)$ containing $G(r)$. It [excludes](SigmaAffineMissing.lean) $r$. Indeed a lift $v$ of $r$ algebraic over $C(H)$ would satisfy $H\Phi(v)+v^3(v+1)=0$ modulo $z$. This algebraic element must then vanish identically by the [unit test](SigmaRecoverAlgebraic.lean). The equation is impossible in the rational ultrafield since $H\ge1$. Thus no [first integral](SigmaAffineBarrier.lean) specializing to a rational function of $r$ can separate $0$ from $-1$ in the sense of the recovery test.
2. Differentiate $H\Phi(r)+r^3(r+1)=r^2cz^2$ by $E$. The right side [still vanishes](SigmaAffineExpansion.lean) modulo $z$. Use $EH=H+1$ and eliminate $H$ to [obtain](SigmaAffineSlope.lean)
$$
W\equiv L(r)/T(r),\quad L(X)=(X^3(X+1)-\Phi(X))\Phi(X),\quad
T(X)=X^3(2X^3+4X^2+6X+3).
$$
Both polynomials give units at $z$ by transcendence of $r$ there.
3. Suppose $z=\alpha q+\gamma+\beta r^n$ over $C$. Necessarily $\alpha\ne0$, since $z$ cannot belong to $C(r)$. Modulo $z$, $q$ specializes to $P(r)=-(\gamma+\beta r^n)/\alpha$. Commutation gives $DW=E(Dr/r)=S\beta n r^n W$, so $y=W/r^n$ [satisfies](SigmaAffineVelocity.lean) $Dy=-nS(\alpha q+\gamma)y$. Apply the line calculation over $F=C(H)$ with $x=q$ and $Dx=\Phi(q)$. The latter polynomial is [irreducible](SigmaAffineCyclotomic.lean) because it has no rational root even in the ultrafield. The resulting [first integral](SigmaAffineIntegral.lean) specializes to
$$
\frac{\Phi(P(r))^i(T(r)r^n)^k}{L(r)^k\Phi(P(r))^j}.
$$
The denominator is nonzero at both $0,-1$. The numerator is zero at $0$ and nonzero at $-1$, since $T(-1)=1$. This [contradicts](SigmaAffineExclusion.lean) the recovery test.
4. Equations omitting $z$ are [excluded](SigmaAffinePair.lean) by the place at $r$. [Transport](SigmaAffineFull.lean) of linear independence to the unrestricted table field and compactness give the finite count.

See the [reproduction instructions](README.md) and [kernel replay log](checks/replay-planes.log).
