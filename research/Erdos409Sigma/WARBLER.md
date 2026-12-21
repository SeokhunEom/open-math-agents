# Superlinear factor complexity for a simple tail

Let $x_0>1$ and $x_{i+1}=\sigma(x_i)-1$. Assume each unitary divisor of each term lies in one of the residue classes $0,1,4,9$ modulo $12$. This is the setting of [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). Write $c(x)=(x/\operatorname{rad}(x))^2$.

## The result

Suppose no term is squarefree. If all terms starting at $a$ are nonsquares and cube-free with $c(x_i)\le B$, let $p(n)$ count the distinct consecutive words of length $n$ in the sequence $c(x_a),c(x_{a+1}),\dots$. Then

$$
  \frac{p(n)}n\longrightarrow+\infty .
$$

[**SigmaWarbler.direct**](SigmaWarblerPaper.lean#L334) proves the alternative for the original iterate. Equivalently, [**an upper bound**](SigmaWarblerPaper.lean#L351) $p(n)\le Kn$ for infinitely many lengths on such a tail forces a squarefree hit. No recurrence hypothesis on the word is needed.

There is a stronger [finite-window conclusion](SigmaWarblerPaper.lean#L238). For all natural $B,K,J$ there is a positive integer $R$ such that whenever

* $n\ge R$, $M\ge Rn$ and $x_a\le 2^{Jn}$,
* every input at positions $a,\ldots,a+M+n-1$ is a nonsquare and cube-free with $c(x_i)\le B$,

the length-$n$ words starting at $a,\ldots,a+M$ take **more than** $Kn$ different values. The bound on $R$ is ineffective. The result leaves open more complicated words and orbits without sufficiently long windows of this type.

## Parsing at one length

[**SigmaWagtail.parse**](SigmaWagtailPaper.lean#L597) is a standalone Mathlib theorem. Suppose at most $Kn$ different factors of length $3n$ occur among starts $0,\ldots,M$. Some length $k$ between $2n$ and $3n-1$ has at most $K$ right-special factors, meaning factors with two or more right extensions. Mark them and the factors at the two endpoints. A path from one marked factor to the next is determined by the initial factor and one extra symbol. The intervening factors are distinct, so this path has length at most $Kn$.

At a mark, jump to its **last** occurrence within the next $n$ positions, staying within $M$. Then take one path to the next mark, if possible. Each pair of moves advances at most $(K+1)n$ positions. In $K+2$ pairs the walk advances at least $n$ positions or reaches the end. Otherwise the first $K+3$ marked factors would be distinct by the choice of the last return.

A short return of positive length $r$ determines a word $U$. If another return at the same marked factor has length $s$ and word $W$, the first $r+s$ letters at the two starts agree since $r+s\le k$. By the returns, those letters are both $UW$ and $WU$. Hence the corresponding affine maps commute. As each positive-length map is expanding, they have the same fixed point. This [identity](SigmaWagtailPaper.lean#L638) allows one center per marker even if the lengths of its short returns vary.

## Arithmetic

The [window reduction](SigmaBlocksAll.lean#L674) gives $x_i=c_i p_i$ for a prime $p_i$ coprime to $c_i$, and $\gcd(c_i,\sigma(c_j))=1$ throughout the window. Each letter acts by $x\mapsto \sigma(c_i)x/c_i+\sigma(c_i)-1$. A factor acts by $(A x+Y)/D$, with center $h=Y/(A-D)$. Take $Z_i$ to be the cumulative inverse slope at cut $i$, and $X_i$ the corresponding state. We have

$$
  Z_{i+1}(X_{i+1}+h_i)=Z_i(X_i+h_i).
$$

The centers belong to a table of bounded size by the parsing result. Their heights are bounded on the scale $V=2^n$. The multipliers may vary freely subject to the cumulative conditions in [Run](SigmaSwiftPaper.lean#L404).

[**SigmaSwift.uniform**](SigmaSwiftPaper.lean#L543) precludes arbitrarily long such paths at arbitrarily large scales. In the ultrapower the $Z_i$ tend to zero in real growth valuation by cumulative expansion. They also tend to zero at one finite place. Indeed the cumulative denominators of the original slopes form a divisibility chain with bounded prime support. If their growth valuations were bounded away from zero at every prime, summing the finitely many logarithmic bounds would contradict their growth. Cross-coprimality ensures that the slope numerators are units at the selected place.

Sum the displayed identity to write $Z_m(X_m+h_m)$ as $Z_0(X_0+h_0)+\sum_{i=1}^m Z_i(h_i-h_{i-1})$. Its coefficients belong to a finite tuple. The sum vanishes at the selected prime by integrality and the bounded table. [Magpie](MAGPIE.md) forces it to vanish at infinity as well. But $Z_m X_m\ge1$ and $h_m\ge0$, a contradiction. The proof first treats lengths $3n$ and then uses monotonicity of factor counts at a fixed set of starting positions.

## Verification

The three application modules compiled and passed individual kernel replay on Lean 4.34.1 with 83 axiom reports. [SigmaWagtailPaper.lean](SigmaWagtailPaper.lean) uses only Mathlib. Its 43 reports also matched after compilation and independent kernel replay on Lean 4.33.1.

For a full source rebuild of 916 OpenAI Math modules and 2,451 application modules, use the [pinned setup](README.md#reproduction) and run

~~~sh
python3 -u check_warbler.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~
