# Growth below four

Let $x_0=n>1$ and $x_{i+1}=\sigma(x_i)-1$. Suppose every unitary divisor of every $x_i$ has residue $0,1,4$ or $9$ modulo $12$. If the orbit has no squarefree term, [**SigmaFourthGrowth.eventual**](SigmaFourthGrowthEventual.lean) proves that for all nonnegative integers $C,d,e$ with $d<e$ there is $J$ independent of $n$ such that
$$
Cj^{3e+d}<x_j^e \qquad(j\ge J).
$$
Thus $x_j/j^\gamma$ tends to infinity for every real $\gamma<4$. The same file gives a squarefree term if a single such power bound in the other direction holds on a subsequence. This leaves open [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) for faster orbits.

[**SigmaFourthSeries.hitting**](SigmaFourthSeriesHitting.lean) proves the finite statement with separate bounds on the two primes, for $d<e$. At every position the distinct primes $a_i,q_i>N$ obey $a_i\equiv1\bmod12$, $q_i\equiv2\bmod3$, $a_iq_i^2\le N^5$, $a_i^e,q_i^e\le N^{e+d}$. Set $X_i=a_iq_i^2$ and $\Phi(q)=q^2+q+1$. The transitions are $X_{i+1}+1=(a_i+1)\Phi(q_i)$. A set of at most $N^{k/(k+1)}$ states hits every such chain of $4m+4$ transitions for all sufficiently large $N$ and $m\ge C(1+\lfloor\log_2(N^5)\rfloor)$. Here $k,C$ depend only on $d,e$. The [orbit argument](SigmaFourthGrowthOrbit.lean) uses $X_i^e\le N^{3e+d}$ to supply both bounds in each slow block.

## The new bounds

Use $h=e+24$. Along a broad sample the primes $a,q$ are both at most $N^{2-1/h}$. The state bound $aq^2\le N^5$ implies $\min(a,q)^3\le N^5$. Apply the moving-curve argument with the smaller prime as the first coordinate and the larger one as the second. Both orientations of the prime pair are available.

* The [axis count](SigmaTallAxis.lean) partitions the long side into intervals of length $N$, using the short-interval bound on the number of partners of a fixed prime. The [quadratic count](SigmaTallQuadratic.lean) uses a subdivision in the other coordinate. Both give bounds of order $N^{1-1/(4h)}$. The [first](SigmaTallAvoid.lean) and [second](SigmaTallFlipAvoid.lean) orientations give [algebraic independence](SigmaFourthCapIndependent.lean) with a label budget depending only on $e$.
* Write $b,r$ for the next pair. Since $aq^2\le br^2$, the [cost](SigmaFourthCapCost.lean) of the Jacobian in the first chart satisfies
$$
aq/r\le\sqrt{ab}\le N^{1+d/e}.
$$
This also gives the two-step margin for the [bounded list of surfaces](SigmaFourthCapSurfaces.lean). In the [local ring argument](SigmaCapacityWindow.lean) it is enough to have a fixed positive gap between $\log(aq/r)$ and $2\log N$.
* In the [counting and continuation argument](CLEAN.md), use $K=\lfloor N^{1/(20e)}\rfloor$. The [strict inequality](SigmaFourthCapMargins.lean) $d/e+11/(20e)<1$ gives all the room needed to [force the scale to be one](SigmaCapacityUnique.lean). This gives a [linear recurrence](SigmaFourthCapStructured.lean) and the [logarithmic length bound](SigmaFourthSeriesLength.lean).

The argument leaves open chains where a prime approaches or exceeds $N^2$, as well as the existence of a sufficiently slow subsequence in a general orbit.

See the [reproduction instructions](README.md) and the [kernel replay log](checks/replay-quintic.log).
