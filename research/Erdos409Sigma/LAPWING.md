# A prime distinguishing two continuations

Let $x_0>1$, $x_{i+1}=\sigma(x_i)-1$. Assume every unitary divisor of each term is $0,1,4$ or $9$ modulo $12$, and no term is squarefree. This is the counterexample hypothesis for [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2).

Suppose $t_i=x_i/\operatorname{rad}(x_i)\le B$ for $i\ge s$, with $x_s>B^4$. Write $X_i=x_{s+i}$ and $c_i=t_{s+i}\operatorname{rad}(t_{s+i})$. Then $X_i=c_iP_i$ with $1<c_i\le B^2$ a square and $P_i>B^2$ prime. Use the reduced slope
$$
\frac{U(i,d)}{V(i,d)}=\prod_{j=i}^{i+d-1}\frac{\sigma(c_j)}{c_j}.
$$

## Every sufficiently late position

By [**SigmaLapwing.direct**](SigmaLapwingAll.lean#L377), for every $k,J\ge0$ there is an $L$ such that **every** $i\ge L$ has a $j$ with $J\le j<i$, a length $d\le L$ and a prime $p\le B^2$ satisfying
$$
 c_{i+r}=c_{j+r}\quad (0\le r<d),\qquad
 v_p(c_{i+d})\ne v_p(c_{j+d}),\qquad
 p^{k+1}\mid V(i,d).
$$
The same prime detects the first disagreement and accounts for the prescribed power in the reduced denominator.

For the [proof](SigmaLapwingAll.lean#L159), classify the $X_i$ modulo $((B^2)!)^{k+B^2}$. For each class occurring arbitrarily late, choose two representatives at positions at least $J$. Their suffixes differ somewhere by [separation](PUFFIN.md). Any sufficiently late position matches one of these residue classes and disagrees with at least one of its two representatives by the first place where those representatives differ. A common bound suffices as there are finitely many classes.

Take the first disagreement and any prime distinguishing the two letters. Its order in either letter equals its order in the corresponding $X$ and is below $B^2$. Up to that disagreement the common affine map gives
$$
 V(i,d)(X_{i+d}-X_{j+d})=U(i,d)(X_i-X_j).
$$
The difference on the left has order below $B^2$ before multiplication by $V$. The initial difference has order at least $k+B^2$, giving [the divisibility](SigmaLapwingAll.lean#L77).

## Two fixed primes

For every $k$ one can [partition a tail](SigmaLapwingAll.lean#L197) into consecutive nonempty intervals of bounded length, each having the three properties above with $J=k$, $i$ its left endpoint and $d$ its length. Label each interval by its witnessing prime. There is [a dichotomy](SigmaLapwingAll.lean#L270).

* Some fixed prime $p\le B^2$ satisfies $n\le C v_p(V(0,n))$ for a constant $C$ and all sufficiently large $n$.
* Two fixed distinct primes $p,q\le B^2$ work for **all** $k$. For each $k$ one can choose the partition, labels and a constant $R$ so that for arbitrarily large $m$ each of the two primes labels at least $m$ of the first $Rm$ intervals.

Suppose also that for every $H$ there are arbitrarily large $m$ with $V(0,i)\le 2^m$ for all $i\le Hm$. Then the [second conclusion holds with an extra property](SigmaLapwingAll.lean#L319). Group the first $Rm$ intervals into $m$ successive groups of $R$. For each of the two primes $p,q$, at least $m/C$ groups contain a nonempty subinterval on which the reduced **numerator** is divisible by that prime to power $k+1$. Here $C$ may depend on $k$ and the qualifying groups can differ for the two primes.

The [orbit application](SigmaLapwingOrbitLow.lean#L28) gives this last conclusion if the number of distinct length-$n$ blocks of the bounded tail of $t$, divided by $n$, fails to tend to infinity. It uses [the small prefix bounds](STARLING.md) and the signed valuation counts in [SigmaGull](SigmaGullPaper.lean#L410). These are necessary conditions. Neither alternative has been ruled out.

## Verification

Use the [pinned dependencies](README.md#reproduction).

~~~sh
python3 check-lapwing.py --lean /path/to/lean/bin/lean --mathlib /path/to/mathlib4
python3 check_lapwing.py --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --oai-root /path/to/math/lean --jobs 2
~~~

The Mathlib proof through **SigmaLapwing.direct** passed in empty build directories on [Lean 4.33.1](checks/lapwing-4.33.1.log) and [Lean 4.34.1](checks/lapwing-4.34.1.log). Each run matched 264 axiom reports and replayed eight modules in the kernel.

The [orbit replay](checks/lapwing.log) on Lean 4.34.1 checked 916 OAI modules and 2,466 application modules, including 28 axiom reports in the two new files. It reached both **SigmaLapwingAll** and **SigmaLapwingOrbitLow**.
