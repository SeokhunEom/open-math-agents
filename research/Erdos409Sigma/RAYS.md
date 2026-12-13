# A moving affine relation must fail early

Write $\Phi(x)=x^2+x+1$. A step from $(x,p)$ to $(y,q)$ means

$$
q y^2+1=(p+1)\Phi(x).
$$

All four entries are primes greater than $N$, with $px^2,qy^2\le N^5$. Neither distinctness within a pair nor residue conditions are needed.

**[Theorem](SigmaRaysAll.lean#L1526).** For integers $B\ge 2,\ N\ge B^{756}$, every chain of length at least $B^{165}$ has a step among the first $B^{46}+2$ satisfying

$$
|v x-b y|>B \qquad\text{for every }1\le v,b\le B.
$$

The coefficients may vary independently at all positions. The length is measured in transitions. No hypothesis on the affine relations in the later portion of the chain is needed. This gives a constraint on long chains. The small-list assertion for chains of a fixed length remains open.

## Two links recover a cubic

Suppose $v x-u=b y$ and $t y-w=c z$ are consecutive relations with positive $v,b,t,c$ and all six parameters of absolute value at most $B$. Write $D=u^2+uv+v^2$ and $a=2u+v$. The expansion of $v^2\Phi(x)$ gives

$$
D^2(p+1)-v^2(D-a b y)=k y^2,\qquad
D^2(q+1)=D^2+b^2(D-a^2)-a b^3y+k\Phi(x).
$$

The same divisibility at the second row eliminates $q$. Substituting $vt x=ut+bw+bc z$ and inverting the expanded quadratic to first order gives $Ck\equiv P+Qz\bmod z^2$. Here $C>0$ and $C,P,Q$ only depend on the six parameters. Since $p\le N^3\le y^2z$, we have $|k|\le 27 B^4z$. The [error](SigmaRaysAll.lean#L168) has size at most $15201 B^{17}z$, less than $z^2$ when $N\ge B^{32}$. Thus $Ck=P+Qz$ exactly.

Eliminating $y,z$ now gives $d p=G(x)$ with a [positive denominator and four integral coefficients bounded in absolute value by $B^{36}$](SigmaRaysAll.lean#L285). The pair $(d,G)$ is determined by the relations. At most $B^{10}$ [possible pairs](SigmaRaysAll.lean#L1416) suffice for the whole box.

## Passing to an integral parameter

Put $H=B^{36}$ and call $(d,G)$ a chart. For consecutive charts and the relation $y=(vx-u)/b$, clear denominators in the transition. The polynomial in $x$ has degree at most five, vanishes at the actual base, and its values at $0,\ldots,5$ are bounded by $14192 H^7$. At each such integer $i$ its value is divisible by $x-i$. Since $x>H^{21}$, all six values vanish. This proves the [polynomial identity](SigmaRaysAll.lean#L494).

Start with $X(T)=x+dT$ and $P(T)=G(X(T))/d$. This polynomial has integral coefficients because $G(x)=dp$. At the next row we might have rational polynomials $Y=V/n$ and $Q=U/m$. But their product $QY^2=(P+1)\Phi(X)-1$ has integral coefficients. The constants satisfy $V(0)=ny,\ U(0)=mq$ with $(m,y)=(n,q)=1$ by the sizes of the denominators and the primality of $y,q$.

By [multiplicativity of polynomial content](SigmaRaysAll.lean#L374), $mn^2$ divides $\operatorname{cont}(U)\operatorname{cont}(V)^2$. Since the two contents divide $mq,ny$ respectively, we deduce $m\mid\operatorname{cont}(U)$ and $n\mid\operatorname{cont}(V)$. Hence [both next polynomials are integral](SigmaRaysAll.lean#L631). This step avoids any common denominator over the segment.

## Return to the same chart

The cofactor polynomial has positive degree, because its value exceeds the height of the chart. The leading coefficient of $P X^2$ is unchanged by a transition. On returning to the same chart, the [positive slope of the base](SigmaRaysAll.lean#L759) must therefore be $d$ again. If the initial index is $i$ and the current slope at $i+j$ is $s_j$, integral and positive, the relation at each step gives

$$
d x_{i+j}\le s_j(x_i+dHj).
$$

In a [return after $k$ steps](SigmaRaysAll.lean#L1070), the displacement $h=x_{i+k}-x_i$ satisfies $0<h\le kH^2$. Positivity follows from strict growth of the state and monotonicity of the chart on this range.

If the base residues modulo $d$ agree as well, translating the entire segment by the parameter $h/d$ produces integral pairs with both entries greater than one. An actual output $qy^2$ with $q,y$ prime has a unique representation as $a r^2$ with $a,r>1$. So the translated segment must follow the actual chain as long as enough rows are available. Iterating gives $x_{i+jk}=x_i+jh$. Taking $j=x_i\bmod(h+1)$ makes this prime divisible by $h+1$, impossible when $1<h+1<x_i$.

## Counting

For $K+1$ covered rows the pairs consisting of a chart and its base residue are [distinct](SigmaRaysAll.lean#L1165) provided $KH^2+1\le N$ and $K+K^2H^2\le L$. Thus $K<|U|H$ for any [cover by a finite chart set $U$](SigmaRaysAll.lean#L1448). For the two-link charts take $K=B^{46}$. Only the first $K+2$ links are used. The two inequalities follow from $N\ge B^{756}$ and $L\ge B^{165}$, contradicting $|U|H\le B^{46}$.

See [64 axiom reports](checks/SigmaRaysAll.axioms.txt) and [kernel replay](checks/replay-rays.log) with Lean 4.34.1. The proof uses the three local modules SigmaRatioAll, SigmaThreeMinAll and SigmaCurveAll, each based on Mathlib alone.
