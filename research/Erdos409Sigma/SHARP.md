# A finite list of rational rules for the next square base

Use the [prime chain hypotheses](DOUBLE.md) on three transitions, at level $N$. In addition, require
$$a_j^9\le N^{10},\qquad q_j^9\le N^{10}\qquad (0\le j\le 2).$$
The final pair still satisfies the prime conditions and $a_3q_3^2\le N^5$.

[**SigmaSharp.rules**](SigmaSharpFinite.lean) proves the following. For each positive integer $k$ there exists a positive integer $d$ such that for all sufficiently large levels there are two finite sets

* at most $N^{d/(d+1)}$ exceptional **starting pairs** $(q_0,a_0)$,
* at most $N^{1/k}$ pairs of rational polynomials $(F,G)$ in three variables.

For every such chain whose starting pair is outside the exceptional set, one of the listed rules has $\deg F,\deg G\le d$ and
$$G(a_0,q_0,q_1)\ne0,\qquad q_2=\frac{F(a_0,q_0,q_1)}{G(a_0,q_0,q_1)}.$$
Degrees are total degrees. The two lists work for the entire level, including merging paths. The degree bound may depend on $k$, and the coefficients may depend on $N$. This does not bound the number of inputs on which a rule works or give termination.

## A sharper differential estimate

Use the [table fields and breadth condition](TABLES.md) along an ultrafilter with $N$ tending to infinity. Write $a,q,b,r,c,z$ for $a_0,q_0,a_1,q_1,a_2,q_2$. Put $\Phi(t)=t^2+t+1$. Suppose the starting pair is broad. For the first step, take partials $P,Q$ dual to $a,q$ over the field $C$ of bounded-height subpower table entries and write
$$[x,y]=r(Px\,Qy-Qx\,Py).$$

The estimate [**basic**](SigmaSharpJacobian.lean) needs just one step, breadth and algebraic independence of $a,q$ over the unlabelled table field. Let $x,y$ be algebraic over $C(a,q)$ and write $D(t)$ for the log denominator. If $D(x),D(y)\le\log N$ and $w=[x,y]\ne0$, then
$$D(w)-2D(x)-2D(y)+\log N+
\max\left(\log\frac{r}{aq},\,\log\left|\frac{w}{xy}\right|\right)\le o(\log N).$$

In the [affine selection argument](DOUBLE.md) retain the signed contribution of the better of the original and test coordinates at the real place. For a modulus $M$ close to $N$, replace $\log N$ above by $\log M$ and subtract $\log\gcd(M,\operatorname{den}(w))$. The latter correction is exact by [reduction of fractions](SigmaSharpCancellation.lean). A violation by a fixed multiple of $\log N$ requires every modulus giving a poor estimate to share a large divisor with that denominator. One such modulus already [bounds the denominator](SigmaSharpCeiling.lean) by a fixed power of $N$. Taking [enough disjoint bands](SigmaSharpBands.lean) of prime factors then forces one band to give a strict gain throughout. The [sum of the gains](SigmaSharpTransfer.lean) over independent copies contradicts the logarithmic Jacobian bound.

For inputs of subpower denominator [**components**](SigmaSharpComponents.lean) gives two separate estimates
$$\log\operatorname{den}(w)\le\log\frac{aq}{Nr}+o(\log N),\qquad
\log|\operatorname{num}(w)|\le\log\frac{|xy|}{N}+o(\log N).$$

## Why the third base is rational

The three-step hypotheses and breadth [give independence](SigmaSharpRational.lean) at the first two pairs and put all six entries in the relative algebraic closure of $C(a,q)$ by the [two-transition estimate](SigmaSharpSurface.lean).

1. [**Walk.small**](SigmaSharpSmall.lean) places every element $s$ of that closure of height at most $(\log N)/8$ in $C$. Apply the estimate twice with $D_s=[s,-]$. For any of the six prime entries $y$, [the first derivative](SigmaSharpShrink.lean) has height at most $0.37\log N$. A nonzero second derivative would have numerator of absolute value less than one. Thus all six coordinates vary affinely along this derivative. [Specializing the identities](SigmaSharpLines.lean) to rational numbers and applying the two-step line obstruction gives $D_s q=D_s r=0$. Also $Pr\ne0$, since otherwise $[b,q]=\Phi(q)/r$ has [too large a denominator](SigmaSharpMoving.lean). This kills both partials of $s$.
2. Put $S=[b,r]/z$. The second transition gives
$$\Phi(r)S=z[c,r]+2c[z,r].$$
Since $z$ is prime, coprime to $\Phi(r)$ and larger than the two bracket denominators on the right, division by $z$ in the definition of $S$ [does not increase the denominator](SigmaSharpLossless.lean). The estimates on the two consecutive pairs now give height at most $(\log N)/8$ for $S$. So $S$ is a [constant](SigmaSharpConstant.lean) and [nonzero](SigmaSharpNonzero.lean).
3. Differentiating the first transition gives [the equation](SigmaSharpFormula.lean)
$$\Phi(q)\,Qr-(a+1)(2q+1)\,Pr=Srz.$$
The partials preserve $C(a,q,r)$ by [implicit differentiation](SigmaSharpField.lean) of a separable minimal polynomial. Thus [**rational**](SigmaSharpRational.lean) places $z$ in that field.

## Passing to finite levels

[Field operations](SigmaSharpOperations.lean) combine rules while controlling total degrees and preserving a nonvanishing denominator at the actual input. At each step a pair of subpower lists is again of subpower size. To obtain a single family of lists, [avoid simultaneously](SigmaSharpEscape.lean) every power-saving exceptional set and every list of size $o(N^{1/k})$ up to any fixed degree. If the finite conclusion fails these conditions generate a proper filter. The resulting ultrafilter has a broad starting pair, but [a subpower list](SigmaSharpPredict.lean) works on it, contradicting [the avoidance conditions](SigmaSharpMenus.lean).

See [reproduction instructions](README.md) and the [kernel replay log](checks/replay-sharp.log).
