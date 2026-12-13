# At most nine records on a rational line

For a positive integer $k$, take prime pairs $(q_i,a_i)$ for $0\le i\le k$ with $a_i\ne q_i$, $q_i\equiv 2\bmod 3$ and

$$N<\min(a_i,q_i),\qquad a_iq_i^2\le N^5,\qquad a_{i+1}q_{i+1}^2+1=(a_i+1)(q_i^2+q_i+1)\quad (i<k).$$

The record is the vector of $k$ consecutive pairs of signed differences $(q_{i+1}-q_i,a_{i+1}-a_i)$.

**[Theorem](SigmaRankOneAll.lean#L3276).** There exists a positive integer $k$ such that for every rational linear subspace of dimension at most one in $\mathbb Q^{2k}$, at most nine records in the subspace occur, even when $N$ may vary between chains.

The [first difference pairs](SigmaRankOneAll.lean#L3297) are therefore covered by a set of size at most nine. This proves [the estimate in H3 for $R=1,2$](SigmaRankOneAll.lean#L3347) in [PR 285538](https://github.com/lefttosolve2/open-math-agents/pull/285538), as $9^{d+1}\le 81^d$ for every positive $d$. It works without a restriction on the coefficients of the line. The proof does not determine $k$ or the optimal bound. H3 asks for arbitrary finite dimension.

## Reduction to a rational graph

Suppose ten distinct multiples $t_j$ of the same record direction occur. Let $(h_i,u_i)$ be the cumulative changes along that direction, with $h_0=u_0=0$. Then

$$q_{ij}=(h_i+x_j)/z_j,\qquad a_{ij}=(u_i+y_j)/z_j,\qquad z_j=1/t_j.$$

The [three coordinate lists](SigmaRankOneAll.lean#L3134) $x,y,z$ are separately injective. Consecutive bases are distinct by prime divisibility. If the cofactor prime $a$ stayed fixed, then $q+1=ad$ and the gap $b=q'-q$ would satisfy $2qb+b^2=q(d+1)+1$. We have $b\ge3$ by the congruences, $b\le d$ by this identity, and $d^2<q+1$ by the box. This gives the [impossible divisibility](SigmaRankOneAll.lean#L2923) $q\mid b^2-1$ with $0<b^2-1<q$. Thus neither prime remains fixed. Proportionality of two lists of prime bases at times zero and one now forces equality by prime cancellation. The same argument applies to the cofactors.

Three consecutive bases [distinguish the times](SigmaRankOneAll.lean#L2990) in any one chain. Indeed $q_i^2+q_i+1$ is coprime to every prime congruent to two modulo three. Solving backwards twice recovers $a_i$ modulo $q_{i+1}^2q_{i+2}^2$, which exceeds the box bound on $a_i$. The values $a_i q_i^2$ strictly increase.

By [the earlier nine-scalar result](PENCIL.md), ten distinct multipliers force [a dependence](SigmaRankOneAll.lean#L2843)

$$\alpha h_i+\beta u_i+\gamma h_i^2+\delta h_i u_i+\epsilon h_i^2u_i=0$$

with coefficients independent of $i$ and not all zero. Wherever $h_i$ is transcendental over the coefficient field, $u_i$ is given by the same [reduced rational function](SigmaRankOneAll.lean#L1851) $f=P/D$ of degrees at most two.

## Two uniformity steps

Assume there are examples of arbitrarily large length. Truncation and [an ultrapower along the lengths](SigmaRankOneAll.lean#L2153) give an infinite sequence over an ordered field $K$, with fixed parameters and distinct triples of consecutive $h_i$. The set of values $h_{i+1}$ must be infinite. Take a subsequence of distinct successors and [a second ultrapower](SigmaRankOneAll.lean#L2010) over its indices. Write $(h,U)$ and $(r,V)$ for the predecessor and successor in this extension. Then $r$ is transcendental over $K$ since each nonzero polynomial has only finitely many roots. The predecessor $h$ is either a scalar in $K$ or transcendental by the same finite-root argument. We have $V=f(r)$ and the observations

$$(r+x_j)^2(V+y_j)=((h+x_j)^2+z_j(h+x_j)+z_j^2)(U+y_j+z_j)-z_j^3.$$

### Recovering the successor

The [recovery lemma](SigmaRankOneAll.lean#L371) applies to any intermediate field containing the left sides. Two observations show that $r$ is algebraic over this field. If a conjugate pair $(w,V')$ with $w\ne r$ gave the same observations, then $V'\ne V$ and

$$y_j(x_j+b)=a x_j^2+c x_j+d,\qquad b=(r+w)/2,\quad a=(V'-V)/(2(r-w)).$$

The quadratic on the right has value $a(r-b)^2\ne0$ at $-b$. Thus four distinct inputs determine these coefficients over $K$. The [formal interpolation argument](SigmaRankOneAll.lean#L207) applies linear functionals vanishing on $1$ and uses a degree-three polynomial identity. It would follow that $(r-b)^2$ is in $K$, contradicting transcendence. In characteristic zero, [uniqueness under embeddings](SigmaRankOneAll.lean#L264) gives recovery of $r$ and hence $V$.

For at least one sample, $D(-x_j)\ne0$ and $P+y_jD$ has degree $m=\max(\deg P,\deg D)$. This observation as a function of $r$ has degree $m+2$. A scalar $h$ would make every right side affine in $U$. The chosen observation would then generate the same field as $r$, impossible by its degree. For transcendental $h$, we have $U=f(h)$ and each right side has degree at most $m+2$. Recovery gives $r\in K(h)$. The [tower formula for degrees](SigmaRankOneAll.lean#L808) forces $r=M(h)$ with $M$ of degree one.

### Eliminating degree one

* An [involution](SigmaRankOneAll.lean#L855) would make the twice-updated product equal the initial one, contradicting strict increase.
* Write a non-affine map as $M(t)=s+c/(t-b)$. In the cleared identity for a sample attaining the full degree, comparing degrees shows that $(t-b)^2D(M(t))$ is a nonzero constant. Thus $D(s)=0$. If $s\ne b$, evaluation at $s$ contradicts $P(s)\ne0$ and $(s+x_j)^2+z_j(s+x_j)+z_j^2>0$. If $s=b$ we have an involution. This [excludes the non-affine case](SigmaRankOneAll.lean#L1141).
* For $M(t)=w t+j_0$ and $\deg P>\deg D$, the leading coefficient comparison gives $w^{2+\deg P-\deg D}=1$. The ordered field and the exclusion of involutions imply $w=1$. The next coefficient at two distinct scales forces $j_0=0$, contradicting [change of base](SigmaRankOneAll.lean#L1461).
* In the remaining case $\deg P\le\deg D$, the same two coefficients [give constants](SigmaRankOneAll.lean#L1563) $A,B,C,R,T$ satisfying

$$(1-w)R=j_0,\quad 2A=w(2A+1),\quad w^2C=C+1,\qquad
 y_j+B=Cz_j,\quad (x_j+R)z_j=Az_j^2+T.$$

Put $H=h-R$, $U_0=U-B$, $V_0=V-B$. After multiplying the observation equation by $z_j^2$, we get a polynomial identity of degree at most five in $z_j$. Evaluation at zero gives $T^2(V_0-U_0)=0$, so $T=0$. Interpolating again without this extra factor gives $w^2V_0=U_0$. The row equations now imply $3(U_0+(C+1)z_j)=4z_j$ for all samples. Two distinct scales give $U_0=0$, hence $V_0=0$, contradicting [change of cofactor](SigmaRankOneAll.lean#L1739).

The resulting [obstruction](SigmaRankOneAll.lean#L1872) excludes an infinite sequence and yields the uniform length by contradiction.

## Verification

The [single Lean file](SigmaRankOneAll.lean) includes the earlier interpolation and prime recovery lemmas so that it imports only Mathlib. Use the pinned Mathlib revision for [4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) or [4.34.1](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).

~~~sh
python3 check-rankone.py --lean /path/to/toolchain/bin/lean --mathlib /path/to/mathlib4
~~~

For a Lake dependency, add `--packages /path/to/project/.lake/packages`. The script checks the source digest, compiles with warnings as errors, matches [163 axiom reports](checks/SigmaRankOneAll.axioms.txt) and runs leanchecker. The [4.33.1](checks/rankone-4.33.1.log) and [4.34.1](checks/rankone-4.34.1.log) verification logs are included.
