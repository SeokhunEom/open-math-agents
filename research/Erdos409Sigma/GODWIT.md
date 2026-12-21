# An obstruction from the projection of the intersection divisor

Let $P,R\in\mathbb Q[T]$. Suppose that for rational parameters $t$ the two values $q=P(t)$ and $r=R(t)$ give coprime integers greater than one, with $q+r$ arbitrarily large and
$$
 \Delta(q,r)=(q+1)r^2+(q^2+q+1)(r+1),\qquad
 \operatorname{rad}\Delta(q,r)\mid q^2r^2-1 .
$$
Order the two polynomials so that $m=\deg P\le n=\deg R$.

## Result

[**SigmaGodwit.forced**](SigmaGodwitParam.lean#L24) gives
$$
 3\le m,\qquad m+2\le n\le3m,\qquad n\ne 2m,\qquad
 m\equiv n\pmod2,\qquad
 |\operatorname{lc}P|^n=|\operatorname{lc}R|^m .
$$
Moreover
$$
 2m<n\quad\Longrightarrow\quad 4\mid m+n,\qquad 7\le\deg(R-P^3).
$$
Both conclusions on the right are conditional on $2m<n$. In particular the possibilities with $m=3$ reduce to $n=5,9$. The [previous bound](CRANE.md) allowed $n<4m$ and $m=2$.

The [separation theorem](SigmaGodwitParam.lean#L14) applies to fixed $P,A,B$ with $A\ne0$. If the pair $P,B\mathbin{/}A$ with **polynomial quotient** fails the [test](SigmaGodwitAll.lean#L372), the error $|B(t)/A(t)-r|$ is uniformly bounded away from zero for $P(t)=q$ and all sufficiently large $q+r$ satisfying the support condition.

For an [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) counterexample the [orbit version](SigmaGodwitParam.lean#L45) applies whenever the product of all exact prime powers with exponent at least two is constant at $q^2r^2$ for at least $2\Delta(q,r)$ steps, with $q,r$ distinct primes. It uses the [translation test](SPOKE.md). Finiteness of the set of all such pairs and termination both remain open.

## The implicit equation

The [arithmetic argument](AVOCET.md) lets us work on a half lattice, with positive leading coefficients. Every complex zero $z$ of $F=\Delta(P,R)$ has $P(z)^8=1$, $P(z)\ne1$ and $R(z)=P(z)^3$. Put
$$
 A=X+1,\qquad U=X^2+X+1,\qquad Y^2+UY+AU=0 .
$$
On the original curve the new ordinate is $Y=(X+1)r$. In the quadratic algebra over $\mathbb C[X]$ form
$$
 H=H_0+YH_1=\operatorname{Res}_T\big(P(T)-X,\ A R(T)-Y\big),\qquad w=m+n .
$$

The [Sylvester determinant](SigmaGodwitCurve.lean#L254) yields $\deg H_0\le w$ and
$$
 m\deg H_1\le mw-m-n
$$
when $H_1\ne0$. Give $X,Y$ weights $m,m+n$. Reducing a power of $Y$ by its quadratic equation cannot increase the weight. In each column the row index is subtracted from the column index plus an allowance of $m+n$ in the first $m$ columns and zero elsewhere. The indices cancel in each term of the determinant.

For conjugation $Y\mapsto -U-Y$ write $N$ for the norm. Up to a nonzero constant, [the norm of $H$](SigmaGodwitCurve.lean#L550) is $A^m\prod_{F(z)=0}(X-P(z))$, with multiplicities. This product without $A^m$ [descends to the rationals](SigmaGodwitCurve.lean#L590). It is $A^a(X^2+1)^j(X^4+1)^k$ since each of the three rational factors is irreducible. The [simultaneous count](SigmaGodwitCurve.lean#L778) keeps those same multiplicities in the norm of $P+R-1$ from [Avocet](AVOCET.md). Thus $m+2n=a+2j+4k$ and $n=a+2k$, whence $m+a=2j$. In particular
$$
 N(H)=\lambda A^{2j}(X^2+1)^j(X^4+1)^k,\qquad
 \lambda\ne0,\qquad w=2(j+k),\qquad m\le2j .
$$

## Comparing the two coordinates

Use the [explicit functions](SigmaGodwitCurve.lean#L854)
$$
 L=X^4+3X^3+4X^2+2X+(2X+1)Y,\qquad
 M=X^4-X^3-2X+(1-2X)Y .
$$
Their norms are $A^4(X^2+1)^2$ and $(X^4+1)^2$. Also $LM=(Y-AX^3)^2$. Put $G=L^jM^k$ and $D=H^2$. Then $N(D)=\lambda^2N(G)$. At each root of $N(G)$, both functions are nonzero on the [point conjugate](SigmaGodwitCurve.lean#L998) to $Y=AX^3$. Indeed the ordinates are distinct there, and the product formula for $H$ forces every zero to have $Y=AX^3$, including the case $A=0$.

It follows that the trace of $DG$ is coprime to $N(G)$. The identity
$$
 D\overline G\,\operatorname{Tr}(DG)=D^2N(G)+\overline G^{\,2}N(D)
$$
gives $N(G)\mid D_1G_0-D_0G_1$ by [taking the second coordinate](SigmaGodwitCurve.lean#L312). This latter polynomial has degree strictly below $4w=\deg N(G)$, so it vanishes. The [coefficient comparison](SigmaGodwitCurve.lean#L1239) now matches the leading coefficients of $X^sD_1$ and $X^sG_1$ relative to $D_0$ and $G_0$, all read at degree $2w$.

* If $n>2m$, take $s=3$. The determinant bound gives zero on the $D$ side. The model gives $2(j-k)$, so $j=k$ and $4\mid w$.
* If $n>3m$, take $s=4$. The determinant again gives zero, while $G=(Y-AX^3)^{2j}$ gives $-2j\ne0$. This [rules out every ratio above three](SigmaGodwitCurve.lean#L1332).
* If $n=2m$, then $\operatorname{lc}R=(\operatorname{lc}P)^2$. [Replacing $R$ by $P^2$](SigmaGodwitCurve.lean#L1494) lowers the weight of the difference of the determinants by at least one. The new determinant is $(\operatorname{lc}P)^{2m}(AX^2-Y)^m$. At $s=3$ this gives $-2m=2(j-k)$, contrary to $2(j+k)=3m$ and $2j\ge m$. See [the boundary argument](SigmaGodwitAll.lean#L108).

Finally, if $n>2m$ then $a=2j-m>0$. All seven abscissas occur as $P(z)$ at zeros of $F$. This gives [seven distinct zeros](SigmaGodwitAll.lean#L224) of $R-P^3$, a polynomial which cannot vanish identically by coprimality. Since $n\le3m$, this excludes $m=2$ on the larger side. In the range $m<n<2m$, parity already excludes $m=2$.

## Reproduction

Use the [pinned dependencies](README.md#reproduction).

~~~sh
python3 check-godwit-core.py --lean /path/to/lean-4.33.1/bin/lean --mathlib /path/to/mathlib4
python3 check-godwit.py --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --oai-root /path/to/math/lean --jobs 2
~~~

The [Lean 4.33.1 core run](checks/godwit-core-4.33.1.log) reproduced 382 axiom checks and replayed six modules using Mathlib. The [full Lean 4.34.1 run](checks/godwit.log) built and replayed 916 OAI modules, then matched 580 axiom reports and replayed all twelve application modules in a fresh build directory.
