# Why four consecutive pairs of derivations are impossible

This note explains the algebraic obstruction used in the [supercubic growth proof](SUPERCUBIC.md). The precise hypotheses and conclusion are in [SigmaNoFrames.exclude](SigmaNoFramesAll.lean#L214). The [sample lemma](SigmaFrameSampleAll.lean#L224) verifies those hypotheses for the four overlapping windows of a hypothetical large family.

## Coordinates and heights

Write $\Phi(X)=X^2+X+1$. In three successive rows $(q,a),(r,b),(z,c)$ we have

$$br^2+1=(a+1)\Phi(q),\qquad cz^2+1=(b+1)\Phi(r).$$

Work in an ultraproduct of the rationals as the level $N$ tends to infinity. Call elements of logarithmic height $o(\log N)$ small. The field $K$ is the relative algebraic closure of $\mathbb Q(q,a,r)$ in the ultraproduct. The sample lemma identifies this field across the four overlapping windows. Write $F$ for the small elements of $K$.

A [point](SigmaNormalizedAll.lean#L125) is an element of $K$ with a denominator of size $N^{o(1)}$ and logarithmic height at most $\log N+o(\log N)$. A [safe derivation](SigmaIntersectionAll.lean#L205) stabilizes $K$ and preserves this condition with $\log N$ replaced by $m\log N$ for every nonnegative integer $m$. A [frame](SigmaFirstFrameAll.lean#L27) consists of two safe derivations with

$$Dq=r,\quad Da=0,\qquad Eq=0,\quad Ea=r.$$

The [space hypotheses](SigmaNormalizedAll.lean#L130) also include the bound on Jacobians normalized by $r^2z$, largeness of the two primes, and three coprimality conditions. The central input $(q,a)$ must be [generic](SigmaLookupAll.lean#L1302) even after conditioning on a label taking at most $N^{1/100}$ values at level $N$. For this input $F$ has transcendence degree at most one over the rationals. All four windows carry frames by the [shared-coordinate construction](RESIDUECOUNT.md).

## Three independent safe derivations

Suppose three safe derivations are independent on $K$. Their [determinant on the coordinates](SigmaNormalizedAll.lean#L220) divided by $r^2z$ belongs to $F$. Applying this estimate to overlapping frames and reducing modulo $z$ yields [a parameter](SigmaResidualSlopesAll.lean#L169)

$$t=\frac{((1-\Phi(r))r^2+\Phi(r))(2q+1)}{\Phi(r)\Phi(q)^2}.$$

Here $q,r$ denote their residues. They are algebraically independent over $\mathbb Q$ by the [congruence theorem](RESIDUECOUNT.md). The image of $F$ is algebraic over $\mathbb Q(t)$, and $r$ is transcendental over that image.

Let $G,H$ be the next frame on $r,b$. The [residue calculation](SigmaResidualSlopesAll.lean#L300) gives two facts about $V=\operatorname{span}_F\{z,Gz,Hz\}$. Its dimension is three, and it cannot contain both $q$ and $r$. Indeed expressing both in $V$ and eliminating the common factor after reduction would give

$$qY(r)=rX(r),\qquad Y(r)\ne0,$$

where $X,Y$ are linear combinations of $2r+1$ and $\Phi(r)^2$ with coefficients algebraic over $\mathbb Q(t)$. [Specializing the cleared identity at zero](SigmaResidueRatioAll.lean#L208), including the successive cases of a vanishing denominator, rules this out.

On the other hand the [shift theorem](SigmaMovingSpaceAll.lean#L249) identifies the spans of successive frames. Two shifts force two earlier coordinates into the same span. This contradicts the residue calculation and [excludes full rank](SigmaMovingSpaceAll.lean#L300).

## Two independent safe derivations

Use the alternating bracket

$$P(x,y)=\frac{Dx\,Ey-Ex\,Dy}{r}.$$

It [takes points to points](SigmaPoissonAll.lean#L122). Genericity and the nonregular inverse of $b$ imply that [every element of $F$ is algebraic over $\mathbb Q$](SigmaConstantFieldAll.lean#L176). In particular every rational derivation kills $F$. Comparing the two frames gives [the scaling formula](SigmaScalingAll.lean#L154) $P(r,b)=zu$ for $u\in F$. The four derivations $P(x,-)$ for $x=q,a,r,b$ are safe.

Take coordinate derivatives $\partial_q,\partial_a,\partial_r$ on $K$ and set $g=r^2z$. The [divergence](SigmaDivergenceAll.lean#L180) of a safe derivation $A$ lies in $F$ and equals

$$\operatorname{div} A=\partial_q(Aq)+\partial_a(Aa)+\partial_r(Ar)-A(g)/g.$$

For $A=P(x,-)$ this is $Tx$, where $T=((\operatorname{div}E)D-(\operatorname{div}D)E)/r$. Thus $T$ sends $q,a,r,b$ to $F$. The [translation lemma](SigmaNoTranslationAll.lean#L284) gives $Tq=Ta=0$, so [the divergence vanishes](SigmaVolumeTraceAll.lean#L215) for every $x\in K$.

Finally take $A=P(br^2,-)$. The [transition identity](SigmaNoFramesAll.lean#L42) gives

$$Aq=-r\Phi(q),\qquad Aa=r(a+1)(2q+1),\qquad Ar=-r^2zu.$$

Substitution into the zero-divergence formula gives $Az=(Ar)\partial_r z$. Since $A(br^2)=0$, the derivation $A-(Ar)\partial_r$ kills $r,b,z$. It must therefore vanish on their relative algebraic closure $K$. But it takes $q$ to the nonzero element $-r\Phi(q)$. This [last contradiction](SigmaNoFramesAll.lean#L150) excludes the remaining rank.
