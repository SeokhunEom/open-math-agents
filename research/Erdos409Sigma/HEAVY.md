# What a quintic return would force

[**SigmaHeavy.uniform**](SigmaHeavyOrbit.lean) concerns the squarefree-iterate step [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). Write $x_0>1$ and $x_{i+1}=\sigma_1(x_i)-1$. Assume the coprime-factor condition of that step and that no iterate is squarefree.

Fix natural numbers $C$ and $k\ge8$. At each sufficiently large $n$ satisfying $x_n\le Cn^5$ put
$$
H=\lfloor n^{1/(k+3)}\rfloor,\qquad M=H^k,\qquad B=H^{k+16}.
$$
Among the last $H^{k+3}$ positions before $n$ there are **more than $M$ disjoint blocks**, each of length $3H+3$, with the following properties.

* At every offset $0,\ldots,3H+1$, all prime factors exceed $M$. Each term has either the form $a q^2$ or the form $a(qr)^2$ with primes $a,q,r$.
* In **each** interval of $H+1$ successive positions starting at any offset $0,\ldots,2H$, a term of the second form occurs. At such a term all three primes are strictly between $M$ and $B$, $a\equiv1\pmod{12}$, and $q\equiv r\equiv2\pmod3$. The prime $a$ differs from $q$ and $r$. Equality $q=r$ is allowed.

See [the block definition](SigmaHeavyPatch.lean), [the counting condition](SigmaHeavyNeighborhoods.lean) and [the balanced factors](SigmaHeavyBalanced.lean). Taking $k$ large locates these repeated primes within arbitrarily small fixed power losses of $n$, with at least $n^{1-\varepsilon}$ such terms for any fixed $\varepsilon>0$ and sufficiently large $n$. The thresholds are uniform in the initial value. This is a necessary condition at a quintic return. The existence or impossibility of such returns in a counterexample remains open.

## Proof

For a counterexample, $x$ increases strictly. In an interval with total increase less than $1/M$ times its initial value, every nontrivial divisor before the endpoint exceeds $M$. Indeed, a divisor $d>1$ guarantees a one-step increase of at least $x_i/d$.

If the next term is also rough above $M\ge3$, the current term cannot be a square. Its [normal form](SigmaHeavyShape.lean) either gives a prime pair or gives $a(uv)^2$ with $a,u,v>M$ and $a$ prime. The [length bound](ROUTE.md) prevents a run of $H+1$ prime pairs at a height polynomial in $H$. Thus in a sufficiently slow block every interval of this length supplies the second form. Under the cap $M^7$, [both $u$ and $v$ are prime](SigmaHeavySeventh.lean). [Diagonal](SigmaHeavyDiagonal.lean) and [residue](SigmaHeavyResidues.lean) arguments apply even when the two primes coincide, using roughness of the next term. The upper bound $B$ comes from the separate height cap $BM^4$.

Divide the chosen segment into $H$ consecutive groups of $2M$ blocks each, with room to spare. Some group has growth less than a doubling since $2^H>H^{5k+16}$ eventually. In that group fewer than $M$ blocks can each contribute an increase of at least $1/M$ times their own starting value. [Count the remaining blocks](SigmaHeavyBlocks.lean) and use $Cn^5\le H^{5k+16}\le M^7$ for large $n$.

The more general [visit bound](SigmaHeavyVisits.lean) avoids any fixed upper limit on the exponent. For each $d,k>0$, once $H$ is large, any segment of length $H^{k+3}$ ending at height at most $H^d$ has more than $H^k$ terms of the form $a(uv)^2$ with $a$ prime and $a,u,v>H^k$. This version allows composite $u$ or $v$.

## Verification

Use the [replay instructions](README.md#reproduction) with `--target SigmaHeavyOrbit`. The dependency set contains 1887 application modules and 916 pinned OpenAI Math modules. See the [additional checks](checks/heavy.log). This supplementary proof uses Lean 4.34.1.
