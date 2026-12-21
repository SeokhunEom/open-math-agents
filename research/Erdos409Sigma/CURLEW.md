# Sixth powers or pairs of fourth powers in a bounded tail

Let $x_0>1$ and $x_{i+1}=\sigma(x_i)-1$. Assume that every unitary divisor of every term is $0,1,4$ or $9\bmod12$, the condition of [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2).

Write $t_i=x_i/\mathrm{rad}(x_i)$. On a tail where $t_i\le B$, let $p(n)$ count the distinct length-$n$ blocks of $t$. Suppose $p(n)/n$ does not tend to infinity.

**If no term is squarefree**, arbitrarily late terms $x$ must satisfy at least one of the following conditions.

* $p^6\mid x$ for a prime $p\ge5$.
* $p^4q^4\mid x$ for distinct primes $p,q\equiv1\bmod3$.

Consequently $t_i\ge3125$ arbitrarily late. In particular [**SigmaCurlew.small_ratio**](SigmaCurlewOrbit.lean#L165) proves the squarefree conclusion for a tail with $t_i<3125$ and the stated complexity hypothesis. The bound on $t_i$ alone is not known to suffice here.

There is also a frequency estimate. Choose any $s$ on the tail with $x_s>B^4$ and $K$ with $B^2\le 2^K$. Set $H=6(9(4K+9)+1)$. For every $L>0$ there are arbitrarily large $m$ such that **simultaneously for all** $m\le j\le Lm$, more than $j$ among $x_s,\ldots,x_{s+Hj-1}$ satisfy one of the two conditions. See [**SigmaCurlew.direct**](SigmaCurlewOrbit.lean#L145).

## A finite estimate with two kinds of exponent

Use the [Dunlin transition](DUNLIN.md) on $n+1$ letters and write $d$ for the reduced denominator from the first $n$. Fix a prime $\ell\ge5$. Say a letter is mixed if each exact prime power $p^e$ in it satisfies all of these tests.

* $e\ge2$ and all prime factors of $e+1$ lie in $\{3,\ell\}$.
* $p\equiv2\bmod3$.
* If $p=\ell$ and $\ell\mid e+1$ then $e+1=\ell$.

If $d\le 2^m$ and $f$ counts the first $n$ letters failing this test, [the length estimate](SigmaCurlewAll.lean#L623) is
$$
 n\le(2\ell-1)\big(3+2m+(4K+4)f\big).
$$

The main idea is a completely multiplicative function $W$. Apply the first matching row.

| Prime $p$ | $W(p)$ |
| --- | --- |
| $p=3$ or $p\equiv1\bmod3$ | $1$ |
| $p=\ell$ | $p-1$ |
| $p\equiv1\bmod\ell$ | $p$ |
| Otherwise | $p^2$ |

Set $h(c)=7$ if $\ell\mid c$ and $1$ otherwise. Let $b(c)$ be $1$ on mixed letters and $16c^4$ elsewhere. For consecutive letters $c,c'$ we prove
$$
 2\ell W(\sigma(c))h(c')\le (2\ell-1) W(c)h(c)b(c).
$$
For a mixed prime power with $\ell\nmid e+1$ or $p$ outside the allowed classes for $\ell$, the weight drops by at least a factor of eight. For $p\equiv1\bmod\ell$ with $\ell\mid e+1$, a factor $\ell$ in the divisor sum earns a discount. At $p=\ell$ the exponent cap bounds the loss. If every factor needs one of the latter two estimates, the transition forces $\ell\nmid c'$. This is why the factor $h$ suffices.

Multiplication telescopes $h$, and $W(d)\le d^2$ gives [the product inequality](SigmaCurlewAll.lean#L513)
$$
 (2\ell)^n\le(2\ell-1)^n\,7d^2\prod_{i<n} b(c_i).
$$

## The residue test

Apply [Starling](STARLING.md) to $c_i=t_{s+i}\mathrm{rad}(t_{s+i})$. These letters are squares. The divisor sums are prime to three, and a divisor sum congruent to two modulo three forces the next letter to be divisible by three. Only $m$ letters can be divisible by three if $d\le2^m$.

At $\ell=5$, suppose all exponents are two or four. A prime $1\bmod3$ with exponent two is excluded by the divisor sum. A single prime $1\bmod3$ with exponent four forces a multiple of three at the next step if no other such prime occurs. Thus outside the two conditions in the opening statement, failures of the mixed test are limited by the cost of multiples of three and boundary terms. [The finite count](SigmaCurlewAll.lean#L989) takes care of the first letter as well. A [more general count](SigmaCurlewAll.lean#L829) works uniformly for primes $5\le\ell\le R$ with the weaker exponent test [Thin](SigmaCurlewAll.lean#L736).

## Checking

~~~sh
python3 check-curlew.py --lean /path/to/lean/bin/lean --mathlib /path/to/mathlib4
python3 -u check_curlew.py --lean /path/to/lean-4.34.1/bin/lean \
  --mathlib /path/to/mathlib4 --oai-root /path/to/math/lean --jobs 2
~~~

The first command checks both Mathlib-only files, with 112 matching axiom reports on [Lean 4.33.1](checks/curlew-4.33.1.log) and [Lean 4.34.1](checks/curlew-4.34.1.log). The second command rebuilds the full dependency tree from the [pinned sources](README.md#reproduction). Its source check covers 916 OpenAI Math modules and 2,462 application modules.

For an incremental check, use [check-curlew-orbit.py](check-curlew-orbit.py) with the same Lean and Mathlib options and replace the other options by `--deps /path/to/objects`. The directory must contain the compiled dependencies through SigmaStarlingPaper. This [Lean 4.34.1 run](checks/curlew-orbit.log) rebuilt and replayed the four Dunlin and Curlew files against cached dependencies, checking 125 axiom reports. See [Dunlin](DUNLIN.md) for the separate replay of the common dependencies.
