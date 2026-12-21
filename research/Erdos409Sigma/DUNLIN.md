# A uniform obstruction for prime-power exponent patterns

Write $\sigma$ for the sum of positive divisors. Take integers $1<c_i\le2^K$ for $0\le i<n$. Assume that for each adjacent pair there are natural numbers $P,Q$ with
$$
 \gcd(c_i,P)=1,\qquad \sigma(c_i)(P+1)=c_{i+1}Q+1 .
$$
Let $d$ be the positive reduced denominator of $\prod_{i<n}\sigma(c_i)/c_i$. Suppose $d\le 2^m$.

Fix any odd prime $\ell$. Call a position exceptional when some exact prime exponent $e$ in $c_i$ has $e+1$ outside $\ell,\ell^2,\ell^3,\ldots$. Let $f$ count these positions. Then [**SigmaDunlin.length**](SigmaDunlinAll.lean#L442) and the [chain lemmas](SigmaDunlinAll.lean#L490) give
$$
 n\le (8K+4)m+(4K+1)+(4K+1)(4K+2)f .
$$
All constants are independent of $\ell$. For instance, when $\ell=3$ this tests exponents $2,8,26,\ldots$ together.

## Why the denominator grows

1. A prime dividing $\sigma(p^e)$ with $e+1$ a power of $\ell$ either equals $\ell$ or is $1\bmod\ell$. This follows by considering the multiplicative order of $p$. Call these primes allowed.
2. Enlarge the exceptional set to include positions with any prime factor outside the allowed set. Only the original exceptions can supply such primes in the numerator. The [enlarged set](SigmaDunlinAll.lean#L290) has size at most $m+(2K+1)f$.
3. After a position outside the enlarged set, $\ell$ cannot divide the next letter. If a prime factor is $1\bmod\ell$ then $\ell$ divides the divisor sum. In the remaining case the letter is a power of $\ell$ and the transition uses coprimality.
4. Discard the enlarged set and the positions just after it, together with the first position. For every remaining letter $c$, all prime factors are $1\bmod\ell$. Each prime power $p^e$ in it contributes a divisor sum divisible by $\ell$ and at most $2p^e$. Removing one $\ell$ per prime factor leaves at most $2c/3$. The removed factors cannot cancel any remaining letter. Multiplying and bounding the discarded factors gives the estimate.

## Application to the orbit

Consider $x_0>1$, $x_{i+1}=\sigma(x_i)-1$ with every unitary divisor of every term congruent to $0,1,4$ or $9\bmod12$. Suppose no term is squarefree. As in [Starling](STARLING.md), suppose $t_i=x_i/\mathrm{rad}(x_i)\le B$ on a tail and the number of different length-$n$ blocks there divided by $n$ does not tend to infinity. Choose any start $s$ on that tail with $x_s>B^4$ and choose $K$ with $B^2\le 2^K$. Set
$$
 c_i=t_{s+i}\mathrm{rad}(t_{s+i}),\qquad A=(8K+4)+(4K+1)+(4K+1)(4K+2)+1 .
$$

By [**SigmaDunlin.direct**](SigmaDunlinOrbit.lean#L57), for each $L>0$ there are arbitrarily large $m$ such that for every $m\le j\le Lm$ and **every odd prime** $\ell$, more than $j$ of the first $Aj$ positions are exceptional for $\ell$. Indeed Starling gives the denominator bound simultaneously up to $ALm$. This leaves higher complexity and unbounded ratios open.

## Checking

[The arithmetic proof](SigmaDunlinAll.lean) imports Mathlib alone. The [orbit proof](SigmaDunlinOrbit.lean) uses the [pinned dependencies](README.md#reproduction).

~~~sh
python3 check-dunlin.py --lean /path/to/lean/bin/lean --mathlib /path/to/mathlib4
python3 -u check_dunlin.py --lean /path/to/lean-4.34.1/bin/lean \
  --mathlib /path/to/mathlib4 --oai-root /path/to/math/lean --jobs 2
~~~

The arithmetic proof passed a clean build and kernel replay with 34 axiom reports on both [Lean 4.33.1](checks/dunlin-4.33.1.log) and [Lean 4.34.1](checks/dunlin-4.34.1.log). The [full checker](check_dunlin.py) includes 916 OpenAI Math modules and 2,460 application modules. The [full log](checks/dunlin.log) records the build and replay milestones.
