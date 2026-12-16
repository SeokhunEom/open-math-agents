# Surfaces of degree four to seventeen

Write $(a,q),(b,r),(c,z)$ for the first three prime pairs in a [chain](SAVING.md) of three transitions. Keep $X_i=a_iq_i^2\le N^5$ at all four positions and require
$$a,q,b,r,c,z\le N^{10/9}.$$

[**SigmaSurfaceDegree.logarithmic**](SigmaSurfaceDegreeLogarithmic.lean) gives absolute positive integers $k,L$ such that at each sufficiently large $N$ one can choose

* at most $N^{k/(k+1)}$ exceptional starting states $X_0$,
* at most $L(\lfloor\log_2(N^5+1)\rfloor+1)$ equations in $\mathbb Q[A,Q,R]$.

Every such chain outside the exception set has a listed equation $P$ with [all the following properties](SigmaSurfaceDegreeGood.lean):
$$P(a,q,r)=0,\qquad P\ \text{irreducible over }\mathbb Q,\qquad 4\le\deg P\le17,\qquad \nabla P(a,q,r)\ne0.$$
In fact each partial that is nonzero as a polynomial is nonzero at that point. One may discard any unused entries from the list. The same list works simultaneously for all chains, including those that merge. With a given extra equation of bounded individual degrees on $(X_0,q,r)$, [a constant number](SigmaSurfaceDegreeEquations.lean) suffices outside a power-saving set of starting pairs.

## A two-dimensional determinant estimate

Use the [table fields](TABLES.md) on a broad sample. Let $C$ be the bounded-height table field and $H=\lfloor N^{1/944}\rfloor$. For large $N$ the six primes are at most $H^{1050}$. All six are algebraic over $C(a,q)$ by the [two-step calculation](SHARP.md).

1. Each polynomially bounded nonnegative integer observation algebraic over $C(a,q)$ admits a [simple root certificate](SigmaCertificatesChart.lean). Clear denominators of the minimal polynomial. Its coefficients become integer polynomials in $a,q$ from a subpower list. Its derivative at the observation is nonzero and polynomially bounded.
2. Given finitely many certificates, choose [one prime](SigmaCertificatesPrime.lean) $p>H^{252}$ avoiding all the derivatives. A bounded number of candidates at each level suffices. Given $p,a\bmod p,q\bmod p$ and a certificate, the observation has boundedly many possible residues. The key $(p,a\bmod p,q\bmod p)$ therefore leaves the other residues available from subpower lists.
3. The pair $a,q$ [remains algebraically independent](SigmaCertificatesSurvive.lean) over the table field conditioned on this key. The six quotients upon division by $p$ are bounded by $H^{798}=(H^{19})^{42}$. If the pair became dependent, the [line estimate](SigmaCellLines.lean) would force affine dependence along a single direction. Its exceptional lists fit the available budget since $504+19\cdot23=941<944$, with 504 from the two residues in the key. The [two transitions](SigmaCellIndependent.lean) exclude this affine motion.
4. Consider $m$ observations of sizes at most $H^{e_j}$, linearly independent over $C$. Transport of independence gives a [nonsingular integer matrix](SigmaPlaneDetTogether.lean) of samples at one level, key and choice of certificates and residues. Simple roots allow [polynomial lifting](SigmaPlaneDetLift.lean) modulo every required power of $p$. Expand the determinant in shifted monomials in the two inputs. Repeated exponents give zero. Using the [count of distinct pairs](SigmaPlaneDetWeight.lean) and the ordinary absolute value bound gives [for every $n$](SigmaPlaneDetCost.lean)
$$
\sum_j e_j\ \ge\ 252\left\lfloor\frac{(6mn-n(n+1)(n+2))_+}{6}\right\rfloor.
$$

## From eighteen layers to a total degree bound

For fixed nonnegative integers $s,t$ put $x=a+sr$ and $y=q+tr$. Each is at most $H^{1051}$ eventually. Take $d=1050\cdot17$, $M=d+1$ and the array
$$r^h x^i y^j,\qquad 0\le h<18,\quad i+j<M.$$
This gives $m=9M(M+1)$ observations. Bounding their exponents by $d+1051(i+j)$ gives sum $md+6306(M^3-M)$. At $n=4M$ this is [strictly less](SigmaSurfaceDegreeSavings.lean) than the preceding lower bound. Thus [a nonzero equation](SigmaSurfaceDegreeDirection.lean) on $(x,y,r)$ has degree at most seventeen in the last coordinate.

The map $C[A,Q][R]\to C[a,q,r]$ is injective on $C[A,Q]$, so [a single prime generator](SigmaPrimitivePrincipal.lean) divides every relation. Apply the [inverse shear](SigmaTiltInverse.lean) to that generator. It divides the chosen equation at each pair of slopes. The degree in $R$ of every shear is therefore at most seventeen. Evaluating at $A=Q=0$ and using the [infinite grid](SigmaTiltGrid.lean) of slopes bounds the degree in $R$ of $P(AR,QR,R)$. [Coefficient extraction](SigmaTiltWeights.lean) bounds the **total** degree of $P$ by seventeen.

## From one sample to all chains

The [coarse list](SAVING.md) supplies logarithmically many state equations. On any prescribed one, $r$ is algebraic over $F(a,q)$, where $F\subseteq C$ is the relatively algebraically closed field of bounded-height entries determined by the level. The [descent of dependence](SigmaSurfaceDegreeRelations.lean) over this field allows the new coefficients to be [chosen by level](SigmaSurfaceDegreeRealize.lean). Minimize the degree. A nontrivial factorization would yield a smaller vanishing factor along the ultrafilter, and any nonzero partial vanishing there would also lower the degree. This gives [irreducibility and nonsingularity](SigmaSurfaceDegreeSimple.lean). The [cubic exclusion](BRANCH.md) supplies the lower bound. Compactness and the union bound for the coarse list give the finite result.

Counting all possible starting states on these surfaces remains open. See the [reproduction instructions](README.md) and [kernel replay log](checks/replay-degree.log).
