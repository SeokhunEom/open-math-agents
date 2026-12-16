# A power saving for starts with four small cofactors

At level $N$ take pairs $(q_i,a_i)$ for $0\le i\le 5$. Require distinct primes $q_i,a_i>N$ in each pair, $q_i\equiv2\bmod 3$, $a_i\equiv1\bmod 12$ and
$$X_i=a_i q_i^2\le N^5,\qquad X_{i+1}+1=(a_i+1)(q_i^2+q_i+1)\quad(0\le i<5).$$

[**SigmaCofactor.starts**](SigmaCofactorStarts.lean) gives an absolute integer $d>0$ such that for every sufficiently large $N$, a single list of at most $N^{d/(d+1)}$ pairs covers $(q_0,a_0)$ for all such chains satisfying
$$a_i^d\le N^{d+1}\qquad(0\le i\le 3).$$
There is no restriction on merging. The square bases can be as large as the quintic bound permits, even when the initial state is far above cubic size. The exponent is existential. This does not settle the case of general cofactors.

## The differential bound

Use the notation and hypotheses on the ultraproduct from [the differential test](TABLES.md). Write $a=a_0,q=q_0,b=a_1,r=q_1$ and let $P,Q$ be partials in $a,q$ over the field $C$ of bounded-height table entries. Define
$$J(x,y)=r(Px\,Qy-Qx\,Py).$$

[**SigmaDouble.cutoff**](SigmaDoubleCutoff.lean) uses one transition, breadth of the input and algebraic independence over the unlabelled table field. Suppose both cofactors $a,b$ have height at most $\log N+o(\log N)$. For **every** nonnegative cutoff $B$ and every $x,y$ algebraic over $C(a,q)$ at cutoffs $\log N,B$ respectively, $J(x,y)$ obeys cutoff $B$. A cutoff bounds both logarithmic height, up to $o(\log N)$, and logarithmic denominator by $o(\log N)$.

For two transitions with the stronger genericity condition allowing a small label, this [contradicts the forced violation](SigmaDoubleTwo.lean). The next sections explain the proof of the cutoff estimate and the passage from generic pairs to an unrestricted count.

### Two disjoint sets of primes

For a positive modulus $M$ close to $N$ measure the cost
$$L=\max(0,\log(aq)-\log(Mr)).$$
Growth of $X_i$ and the two cofactor bounds make $L$ small compared with $\log N$ when $\log M$ is sufficiently close to $\log N$. Write $D(t)$ for the log denominator of a rational number and $S(t)$ for $\log\max(1,|t|)$. For $z=J(x,y)$ the gain used in the estimate is
$$D(Mz)-2D(x)-2D(y)+\max(0,S(Mz)-S(x)-S(y)).$$
In a violation all three entries are nonzero.

[**Offers**](SigmaDoubleOffers.lean) shows that a violation supplies a fixed $\varepsilon>0$ and parameters $k,K$ for [affine selection](HASH.md) such that the gain exceeds $L+\varepsilon\log N$ for every eligible $M$ on a set in the ultrafilter. Here $N^k\le M^{k+1}$, $M\le N$ and every prime factor $p$ satisfies $N\le p^{K+2}$ and $p^k\le N$.

Indeed, choose a large $k$ first. If one modulus has insufficient gain on a set in the ultrafilter, use a second range starting at $k'>K+2$. The two moduli are then [coprime](SigmaDoubleBand.lean). A small gain for both bounds the denominator of $z$ by [Bézout](SigmaDoubleBezout.lean) and bounds its real size by the second part of the gain. These [joint estimates](SigmaDoubleJoint.lean) contradict the violation.

### Relative Jacobians with shared data

1. Retain [finitely many parameters](SigmaDoubleParameters.lean) from $C$ witnessing algebraicity of $x,y$. Choose [large sparse samples](SigmaDoubleFiberPacket.lean) sharing their values. The label lists for this step have subpower size. Use affine selection for a common congruence $Mw=B_0+a+C_0q$ with $w$ a positive integer. The selections preserve every prescribed condition from the ultrafilter in the [limiting sample](SigmaDoubleSelect.lean).
2. Count the congruence parameters and the numerators and denominators of the retained constants once. Take an algebraically independent subfamily spanning these data up to algebraicity, then [arbitrarily many independent pairs](SigmaDoubleIndependent.lean) over it. The partials on each copy restrict to the required derivatives on the algebraic functions of its pair by [uniqueness](SigmaDoubleMatch.lean).
3. Each pair admits [four charts](SigmaDoubleCharts.lean) with ordinary determinants relative to $(a,q)$ given by
$$
(a,q):1,\quad (w,q):1/M,\quad (br^2,q):q^2+q+1,\quad (x,y):z/r.
$$
The full matrix is block triangular. Normalize the logarithmic Jacobian per row by $Mr$, which has zero total log cost by the product formula. At primes of $M$ use the common congruence, at $r$ the square multiple, and at remaining finite places the raw coordinates. These choices cover the [finite support costs](SigmaDoubleFinite.lean). At infinity the raw chart costs at most $L$. Wherever the probe $(x,y)$ improves the estimate, [select it](SigmaDoubleBenefit.lean).
4. The [relative Jacobian bound](SigmaDoubleBound.lean) now makes the total gain less the costs at most the shared expense plus an arbitrarily small multiple of $\log N$ up to a constant. The shared expense is $O(\log N)$ independently of the number of rows. [Taking enough rows](SigmaDoubleAmplify.lean) contradicts the fixed profit per row.

## From differential bounds to all starts

* Assume the power saving fails. A [filter avoiding sublinear lists](SigmaCofactorCompact.lean) gives a broad starting pair with the cofactor exponents tending to one. Breadth [passes forward](SigmaCofactorForward.lean) by the divisor bound for predecessors.
* For each of the first three pairs, [avoiding small lists of plane curves](SigmaCofactorGeneric.lean) would give the required genericity for the two-transition contradiction. Thus a [single list](SigmaCofactorTriple.lean) of at most $N^{1/384}$ bounded-degree equations meets all three pairs on a set in the ultrafilter.
* The [rigid path argument](RIGIDPATHS.md) either finds an exceptional pair or produces polynomial charts. In the latter case [one of the first two charts](SigmaCofactorDirect.lean) has $a$ a polynomial in $q$ of degree two or three. The small cofactor bound lets one [reverse the coordinates](SigmaCofactorSparse.lean) in the estimate for turning paths. [Combining the lists](SigmaCofactorCover.lean) puts one of the first four pairs in a set of size at most $N^{95/96}$. This [contradicts breadth](SigmaCofactorRare.lean).

The full verification uses Lean 4.34.1, Mathlib and OAI. See the [instructions](README.md) and [kernel replay log](checks/replay-double.log).
