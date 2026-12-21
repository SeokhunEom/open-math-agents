# Local returns of prime divisors in the divisor-sum iteration

Let $x_0>1$ and $x_{i+1}=\sigma(x_i)-1$. Assume that every unitary divisor of every term is $0,1,4$ or $9$ modulo $12$. In [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) the goal is a squarefree term.

## Necessary condition for a counterexample

Put $X=x_N$. Keep the primes $p\le N$ with $p\not\equiv 7\bmod 12$ or $p^7\le X$. For a kept prime, a visit is an index $i<N$ with $p\mid x_i$ and $p^5\le x_i$. Let $T_p$ count visits $i$ with both properties below.

* At least $r$ earlier visits $j$ satisfy $i-j<L$ and $x_i^k<x_j^k X$.
* At least $r$ later visits $j$ satisfy $j-i<L$ and $x_j^k<x_i^k X$.

Define

$$
 E=\sum_{p\ \mathrm{kept}}\frac{\max(0,T_p-\tfrac{70}{13}\log p)}{p-1}.
$$

[**SigmaHarrier.required**](SigmaHarrierPaper.lean#L19) proves that if no term is squarefree then there is a positive integer $d$ such that for every $\delta>0$ and all sufficiently large $N$,

$$
 E>\frac{\log X}{2(5d+1)}
$$

**simultaneously** for all natural $a,k,L,r$ with $k,L>0$, $N\le aL$ and $(a+k)r\le(\log X)^{1-\delta}$. For example, $a,k,r$ can all be the integer part of $(\log X)^{1/3}$, with $L=\lceil N/a\rceil$.

[**SigmaHarrier.target_iff_local**](SigmaHarrierPaper.lean#L128) gives an exact criterion. R2.H2 holds if and only if, on every admissible orbit, for every positive integer $m$ there is $0<\delta<1$ such that infinitely many $N$ admit parameters as above with $(a+k)r\le(\log N)^{1-\delta}$ and $mE\le\log N$. A prime hit makes the orbit constant and leaves only finitely many visits. Taking $r$ larger than their number makes $E=0$. The upper bound in this criterion remains open.

## Estimate

1. [Condor](CONDOR.md) supplies $d>0$ with $x_i^d>i^{5d+1}$ eventually. The [fifth-root cutoff](SigmaKestrelPaper.lean#L465) costs a finite constant. Indeed at most four distinct prime divisors of a term can exceed its fifth root, and their reciprocal weights then decay with exponent $1+1/(5d)$. Primes above $N$ cost at most $\log X/\log N$.
2. For the excluded primes congruent to $7$ the total cost is at most $85$ by a two-step estimate. An elementary character calculation gives the [logarithmic mass](SigmaOspreyPaper.lean#L857) of the remaining primes as at most $\tfrac34\log N+\tfrac1{28}\log X+O(1)$. Multiplication by $70/13$ leaves precisely $\tfrac{21}{26}(\log X-5\log N)$ from the original $\log X$. The power gain absorbs bounded terms and the tail.
3. Deleting at most $B$ visits per prime costs [at most](SigmaOspreyPaper.lean#L1136) $B(20+16\log\log N)$. To retain the [two-sided visits](SigmaOspreyPaper.lean#L1313), label each visit by $\lfloor i/L\rfloor+\lfloor\log_X(x_i^k)\rfloor$. Both summands are nondecreasing, so matching labels match both coordinates. Discard the first and last $r$ visits in each class. The deletion count per prime is at most $2(a+k)r$. The resulting [local estimate](SigmaOspreyPaper.lean#L1407) holds over the full range stated above.

## Reproduction

[SigmaOspreyMathlib.lean](SigmaOspreyMathlib.lean) proves the analytic and combinatorial estimate assuming the power gain. It passed compilation and kernel replay on **Lean 4.33.1 and 4.34.1** with 56 identical axiom reports. Use the standalone file separately from the split modules.

The three new split modules passed individual compilation and kernel replay with 65 axiom reports on Lean 4.34.1. To include the proof of the power gain, use the [pinned setup](README.md#reproduction) and the following command for 916 library modules and 2,606 application modules.

~~~sh
python3 -u check_harrier.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~
