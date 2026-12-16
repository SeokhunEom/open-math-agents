# The first and third square bases

In [three prime transitions](DOUBLE.md) write $(a,q),(b,r),(c,z)$ for the first three pairs. In addition to the quintic cap at all four positions, assume
$$a,q,b,r,c,z\le N^{10/9}.$$

## Uniform conclusions

* [**SigmaRecover.curves**](SigmaRecoverCurves.lean). For each nonnegative integer $d$, there is a positive integer $k$ such that for every sufficiently large $N$ and every list of at most $N^{1/k}$ nonzero polynomials $P\in\mathbb Q[X,Y]$ of individual degrees at most $d$, the number of starting pairs $(q,a)$ satisfying at least one equation $P(q,z)=0$ is at most $N^{k/(k+1)}$. The coefficients are unrestricted.
* [**SigmaLogarithm.congruences**](SigmaLogarithmCongruences.lean). Fix nonnegative integers $d,h$. The same type of estimate holds for $z\mid P(q)$ with $P\in\mathbb Z[X]$ nonzero of degree at most $d$ and coefficients of absolute value at most $N^h$. Here $k$ may depend on both $d$ and $h$.

The polynomials can vary with the level. The count includes chains that merge. The congruence result extends the [adjacent estimates](PLACE.md) to a pair with one intervening position under the stated size bounds. These hypotheses do not cover general prime chains or all orbits.

## Recovering a residue from an invariant

Use the [table fields](TABLES.md) and the [three-step differential estimates](SHARP.md) at a broad sample. Write $C$ for the bounded-height table field. Take commuting partials $P,Q$ over $C$ dual to $a,q$ and put
$$
\Phi(X)=X^2+X+1,\quad D=\Phi(q)Q-(a+1)(2q+1)P,\quad E=(a+1)P.
$$
We work inside the relative algebraic closure of $C(a,q)$. The identities already available are
$$
H=br^2=(a+1)\Phi(q)-1,\quad cz^2+1=(b+1)\Phi(r),\quad Dr=Srz,\quad S\in C.
$$

1. The derivations $D,E$ [commute](SigmaRecoverCommuting.lean). We have $Dq=\Phi(q)$, $DH=0$, $EH=H+1$. The [first integrals](SigmaRecoverInvariants.lean) of $D$ are algebraic over $C(H)$. Indeed, for any derivation over $C(H)$, subtract a multiple of $D$ to kill $q$. The new derivation kills $a$ and hence the whole surface field.
2. Modulo $z$ we have $H=-r^3(r+1)/\Phi(r)$. Since $r$ is transcendental there over $C$, so is this [rational function](SigmaRecoverGraph.lean). Consequently the [field $C(H)$](SigmaRecoverState.lean) embeds in the residue field. A [nonzero algebraic element](SigmaRecoverAlgebraic.lean) over it cannot vanish modulo $z$, by the nonzero constant coefficient of its minimal polynomial.
3. Suppose $Pz=0$. Then $W=Er/r$ satisfies $DW=E(Dr/r)=0$. The identity
$$
F(H,r)=H\Phi(r)+r^3(r+1)=r^2cz^2
$$
and its [derivative under $E$](SigmaRecoverSlope.lean) give
$$F(H,r)=0,\qquad (H+1)\Phi(r)+(H(2r+1)+4r^3+3r^2)rW=0 \pmod z.$$
The denominators here are units at $z$ by [integrality of the partial derivatives](SigmaRecoverEuler.lean).
4. Set $v=HW$, $t=H+1-2v$, $L=(v-t)^2+2Hvt$, $M=2v^2-3tv+Hvt+t^2$. These two equations [give](SigmaRecoverFormula.lean) $L+rM=0$ modulo $z$, so
$$
H(L^2-LM+M^2)M^2+L^3(L-M)=0\pmod z.
$$
This expression is a first integral, so the same equality holds before reduction. But $H\ge1$. At $H=1$ four times the left side is $(2L^2-LM)^2+(LM-2M^2)^2+2L^2M^2$. Increasing $H$ with $L,M$ fixed cannot decrease it. Thus $L=M=0$, [impossible](SigmaRecoverPositive.lean) with $t+2v=H+1$ and $H\ge1$.

Hence [**$Pz\ne0$**](SigmaRecoverMotion.lean). Since $Pq=0$ and $Qq=1$, the pair $q,z$ is algebraically independent over $C$. Transport to the [full table field](SigmaRecoverOuter.lean) and compactness prove the first conclusion.

## A logarithmic obstruction to residue dependence

Let $[x,y]=r(Px\,Qy-Qx\,Py)$ and put $T=[z,q]/z=rPz/z$. Suppose $T\in C$. Since $Dr/r=Sz$,
$$ D(Pz/z)=-S Pz.$$
The commutator formula $P(Dz)=D(Pz)-(2q+1)Pz$ now gives a [logarithmic primitive](SigmaLogarithmPotential.lean)
$$
Y=-\frac{Dz/z+Sz}{2q+1},\qquad PY=Pz/z.
$$
The derivation $d=(z/Pz)P$ over $C(q)$ satisfies $dz=z$ and $dY=1$. This [forces algebraic independence](SigmaLogarithmIndependent.lean) of $z,Y$ over $C(q)$. Indeed $z^iY^j$ belongs to the generalized eigenspace of eigenvalue $i$, and within one eigenspace the powers of the transcendental $Y$ are independent. But both entries lie on our surface and the partials give [a contradiction](SigmaLogarithmPrimitive.lean).

If $[z,q]/z$ were integral at $z$, division by $z$ would leave its denominator unchanged. The [sharp bounds](SigmaLogarithmScaling.lean) would give height at most $(\log N)/8$, forcing the quotient to lie in $C$. This contradicts the [logarithmic obstruction](SigmaLogarithmRatio.lean). Thus $[z,q]$ is a [unit](SigmaLogarithmUnit.lean) at $z$. Applying $[z,-]$ to $P(q)/z$ then descends through successive polynomial derivatives, excluding [every nonzero polynomial](SigmaLogarithmAvoid.lean) over $C$ that vanishes at the residue of $q$. Compactness gives the second conclusion.

See [reproduction instructions](README.md) and the [kernel replay log](checks/replay-recover.log).
