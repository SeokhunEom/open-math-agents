# Divisors at the fifth-power boundary

This is a partial result for [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). It combines [frequent triples](TRIO.md) with [simultaneous algebraic recovery](HARBOR.md) and handles the remaining fourth-power transitions directly.

## Statement for the original orbit

Write $x_0=n>1$, $x_{i+1}=\sigma(x_i)-1$. Suppose every coprime factorization $x_i=ab$ has $a$ congruent to one of $0,1,4,9$ modulo $12$. By [**SigmaSail.boundary**](SigmaSailOrbit.lean), if no term is squarefree and there is no positive integer $d$ for which
$$
x_i^d>i^{5d+1}\qquad\text{for all sufficiently large }i,
$$
then the following family exists. The family also exists for any counterexample with $x_i\le C i^5$ at arbitrarily large indices.

Use an ultrafilter $u$ on a sample index $j\in\mathbb N$. There are [scales, radii, exponents and positions](SigmaSailSample.lean) $M,H,K,p$ depending on $j$. We have $M=H^K$ with $H,K\to\infty$, so $H$ grows more slowly than every fixed positive power of $M$. The following statements hold along $u$.

* The starting term $x_p$ is $a(qr)^2$ for distinct primes in $(M,H^{K+16})$, with $a=1\bmod12$ and $q=r=2\bmod3$ in the sense of congruences. A [run](SigmaSailBlock.lean) of $H$ successive transitions begins there. Each input has one of the shapes $a q^2$, $a q^4$, $a(qr)^2$ with distinct primes in the indicated factorization.
* For **each** shift $m=m(j)$ with $0\le m\le H$, the values $x_{p+m}$ are [broad](SigmaTablesBroad.lean). For every natural number $e$ and every list $V(M)$ of natural numbers with $|V(M)|^{e+1}\le M^e$ for all sufficiently large $M$, the sampled values avoid $V(M)$ along $u$.
* Fix any such shift with $H-m\to\infty$. For every positive integer $h$ one can keep a finite set of prime divisors observed at fixed offsets after this shift (including offset zero), and a **single label** from lists of at most $M^{1/h}$ possibilities. For every fixed $i\ge0$ and **every** sequence of divisors of $x_{p+m+i}$, the corresponding element of the rational ultrapower is algebraic over the [lookup field](SigmaLookupAll.lean) of the label and those retained primes. This includes $x_{p+m+i}$ itself. See [the precise recovery predicate](SigmaSailRestore.lean) and [the shift theorem](SigmaSailShift.lean).

The retained primes and the label may depend on the shift and on $h$. A single encoding for all positions $i=i(j)$ in a growing run does not follow. Neither strict improvement of the growth exponent nor termination has been proved.

## A polynomial transition

[**SigmaWake.seed**](SigmaWakeSpace.lean) strengthens the closed field in the [mixed-chain argument](HARBOR.md). The same field $E$ simultaneously has the following property. Fix any positive integers $k,w$ and any nonconstant $P\in\mathbb Q[t]$. Suppose
$$
M\le X=a q^k\le M^w,\qquad Y=(a+1)P(q)-1=b y^2,
$$
where $a,q,b$ are positive integers, $\gcd(q,ak)=1$, and $y\ge M$ is prime. Then $X\in E$ implies $a,q,Y\in E$. The two inputs need not be prime. See [the hypotheses](SigmaWakeTransition.lean), [the degree test](SigmaWakeDegree.lean) and [the closure theorem](SigmaWakeClosed.lean).

If $q$ is transcendental over the current field, take a derivation $D$ fixing that field and satisfying $Dq=q$. Necessarily $Da=-ka$. If $DY$ survives at $y$, the output gives a full contribution to the Jacobian bound. Otherwise reduce the equations $Y=DY=0$ at $y$. In the characteristic-zero residue field we obtain
$$
kP(q)(P(q)-1)+qP'(q)=0.
$$
This polynomial is nonzero by degree. The residues of $q$ and $X$ are [algebraic](SigmaWakeCritical.lean) over $\mathbb Q$. The residue of $q$ cannot be zero since $q$ and $a$ are coprime and the two equations would also force the residue of $a$ to be zero.

Evaluate the minimal polynomial of the residue of $q$ at $q$. It gives a vanishing element with nonvanishing derivative by separability. Do the same for $X$ to get a vanishing differential constant, nonzero since $X\ge M\to\infty$. [Match their orders](SigmaWakePair.lean) at $y$ by taking a quotient of powers. It is a unit with a pole in its logarithmic derivative. Away from $y$ the [two starting coordinates suffice](SigmaWakePrices.lean). Thus we can always [charge one full unit](SigmaWakeFull.lean), which is impossible at the end of the closure construction.

## Passage to the samples

The case $k=4$, $P(t)=1+t+t^2+t^3+t^4$ handles fourth powers even when their immediate successor involves two distinct squared primes. In conjunction with the original closure theorem this proves [forward propagation for every divisor](SigmaSailDivisors.lean) through the [three possible shapes](SigmaSailAdjacent.lean). Apply induction to fixed offsets. Select a finite subset of [observed prime divisors](SigmaSailPrime.lean) as a transcendence basis after the label has been fixed.

For any sufficiently large fixed $k$ and any $C$, a late return $x_n\le Cn^5$ gives [more than $M/2$ starts](SigmaSailBoundary.lean) at $H=\lfloor n^{1/(k+3)}\rfloor$, $M=H^k$. In the weaker hypothesis of the main theorem choose $d=2(k+3)$ and [take the return late enough](SigmaSailLevels.lean) that $x_n^d\le n^{5d+1}$ implies $x_n\le H^{5k+16}$. Use [successively larger exponents](SigmaSailChoose.lean) to get narrow bands. Sampling starts while avoiding sets of density zero gives broadness by strict increase of the orbit. Specifying any offset at most $H$ costs only a subpower list. The membership claims along the ultrafilter are made separately for each choice of offset or divisor.

## Verification

Run [the checker](README.md#reproduction) with `--target SigmaSailOrbit`. This target uses 2351 application modules and 916 pinned OpenAI Math modules. The [individual verification record](checks/sail.log) covers the 31 new Lean 4.34.1 application modules. The full collection combines the source trees from the growth and field-closure arguments.
