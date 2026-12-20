# Growth below seven halves

Set $x_0=n>1$ and $x_{j+1}=\sigma(x_j)-1$. Suppose every unitary divisor of every $x_j$ has residue $0,1,4$ or $9$ modulo $12$ and that no $x_j$ is squarefree. These are the counterexample hypotheses for [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2).

[**SigmaProductGrowth.eventual**](SigmaProductGrowthEventual.lean) proves that for all nonnegative integers $C,d,e$ with $2d<e$ there is a threshold $J$ independent of $n$ such that
$$
Cj^{3e+d}<x_j^e \qquad (j\ge J).
$$
In particular $x_j/j^\gamma$ tends to infinity for every real $\gamma<7/2$. This leaves open the endpoint and the possible existence of faster growing orbits.

[**SigmaSeries.hitting**](SigmaSeriesHitting.lean) proves the finite statement of [WIDE](WIDE.md) with the weaker restriction $2d<e$. Thus the sets of size at most $N^{k/(k+1)}$ meet all logarithmically long prime chains in the range $(a_iq_i)^e\le N^{2e+d}$, with $a_i,q_i>N$, the same residue conditions, and $a_iq_i^2\le N^5$. The constants $k$ and the multiplier on the logarithm may depend on $d,e$. The same [block argument](SigmaProductGrowthHit.lean) and [descent](SigmaProductGrowthDescent.lean) yield the orbit statement.

## The two budgets

Write $F$ for the [bounded-height table constants](TABLES.md) and $T$ for the [common chart](SigmaWideChart.lean) of bounded functions in the common algebraic closure with listed denominators. We work on the two-sided word used for the [recurrence](DYNAMICS.md). Put $\eta=d/e$ and fix $\eta<\delta<1/2$. For each position $f$ write $a,q$ for its primes, $r$ for the next base and $P,Q$ for the dual derivations. Define
$$
J_f(u,v)=r(Pu\,Qv-Qu\,Pv),\qquad H_{fg}=J_f(a_g,q_g)/r_g.
$$
The relative areas [compose](SigmaRelativeAreaTransition.lean) as $H_{fh}=H_{fg}H_{gh}$. The denominator of $H_{fg}$ is exactly the denominator of $J_f(a_g,q_g)$ on the ultrafilter by [the two expressions for that area](SigmaRelativeAreaReduction.lean).

1. **Joint denominators.** The [Jacobian bound](SHARP.md) limits the denominator of each area on integral arguments to $N^{\eta+o(1)}$. [Three areas](SigmaCombineJoint.lean) of the form $J_f(X,q),J_f(Y,q),J_f(a_g,q_g)$ have a common denominator with the same bound. The key [two-slope observation](SigmaJointPair.lean) is that the common denominator of $x,y$ divides $|j-i|$ times the common denominator of $x+iy,x+jy$. For $m+1$ fixed slopes, discard the minimum valuation of a denominator for each prime separately. The [product of all the denominators](SigmaJointProduct.lean) times $(m!)^m$ is divisible by the $m$-th power of the desired common denominator. [Average before taking the limit](SigmaCombineBudget.lean), then [apply twice by bilinearity](SigmaCombineTriple.lean).
2. **Alternative continuation.** If a graph matching a pair takes $q$ at the following position to $tq'$ for $t\in F^\times$, the corresponding cofactor goes to $a'/t^2$. A failure of exact matching therefore gives a position $f$ with $t\ne1$ and an alternative
$$
xy^2+1=(a/t^2+1)\Phi(tq),\quad \Phi(z)=z^2+z+1,\quad x,y\in T,\quad y\notin F.
$$
Without any such alternative the [matching extends directly](SigmaExtendedExtend.lean). Otherwise fix one alternative for the entire word. At the prime $r$, [separation](SigmaAlternateSeparate.lean) makes $y$ a unit. Differentiating the displayed equation gives
$$
r\Phi(tq)=yt^2\big(yJ_f(x,q)+2xJ_f(y,q)\big).
$$
[Eliminate the cyclotomic factor](SigmaAlternateDivide.lean), then [cancel the prime](SigmaAlternateRemove.lean). The common denominator $D_f\le N^\delta$ clearing the two tests and the relative area has $D_f/y\in T$, after allowing constant factors. Applying the same calculation at $g$ gives [the complementary bound](SigmaRelativeAreaAlternative.lean) $D_gH_{gf}/y\in T$ for some $D_g\le N^\delta$.
3. **Use both estimates together.** After scaling by table constants, write $y$ as a [positive integer](SigmaRelativeAreaNormalize.lean) $M$ with $M\mid D_f$. Write $MH_{fg}$ up to another constant as $A/B$, with [numerator](SigmaRelativeAreaSecond.lean) $A\le D_g$ and $B$ the original denominator of $MH_{fg}$. Since the denominator of $H_{fg}$ divides $D_f$, [cancellation](SigmaFractionalCancellation.lean) gives $MB\le D_f$. The [total cost](SigmaFractionalHeight.lean) for $M,A/B$ in the Jacobian inequality is at most $\log M+\log A+\log B\le 2\delta\log N$. This forces algebraic dependence. Hence [every relative area](SigmaRelativeAreaDependence.lean) is algebraic over $F(y)$.
4. **Transfer.** For a nonconstant small integer the [mixed bracket](SigmaHalfBandBracket.lean) has height strictly below $\log N$ since both primes are bounded by $N^{3/2}$. The [incoming tangent](SigmaHalfBandUnit.lean) then makes all elements algebraic over $F(y)$ integral at every new prime. With [exchange](SigmaHalfBandExchange.lean), this supplies exactly the [conditional scale hypotheses](SigmaWideRoute.lean) required to propagate matching. The [finite types and recurrence](SigmaWideStructured.lean) argument continues unchanged.

See the [reproduction instructions](README.md) and the [kernel replay log](checks/replay-quintic.log).
