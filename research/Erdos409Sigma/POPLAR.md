# Exact monomial classification at a fifth-power sample

[Problem R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) concerns the iteration $x_{j+1}=\sigma(x_j)-1$. This result rules out a family of algebraic explanations of slow growth. Both growth above the fifth-power boundary and termination remain open.

## Statement

Take a strictly increasing [chain](SAIL.md) with no squarefree term. Assume that for every positive integer $d$, there are arbitrarily large $j$ with $x_j^d\le j^{5d+1}$. [SigmaPoplar.necessary](SigmaPoplarPaper.lean#L1136) supplies a [sample](SigmaSailSample.lean) of starts $p$ at growing levels $M=H^k$, with $H,k\to\infty$. At the starts,
$$
X=x_p=a(qr)^2,
$$
where $a,q,r$ are distinct primes in $(M,H^{k+16}]$. All statements about sequences are along the sample ultrafilter. In the rational ultrapower let $F$ be the field of sequences of logarithmic height $o(\log M)$. For **every** fixed integer triple $(i,m,n)$,
$$
a^i q^m r^n\ \text{is algebraic over}\ F(X)
\quad\Longleftrightarrow\quad m=n=2i.
$$
The algebraic monomials are exactly the powers of $X$. [SigmaPoplar.weights](SigmaPoplarPaper.lean#L1086) applies to every such split at any sample. The field $F$ here uses negligible height. It is contained in the larger field of listed bounded-height sequences used in [Bay](BAY.md).

This classification allows equations with a two-dimensional set of exponent differences after identifying powers of $X$. It does not yet give algebraic independence of all three primes.

## The arithmetic step

[SigmaPoplar.support](SigmaPoplarPaper.lean#L747) works without an orbit. Suppose $M\le X<M^6$ and $X$ avoids every list depending only on $M$ of size at most $M^{k/(k+1)}$ for any fixed natural $k$. Take a pairwise coprime natural factorization $X=a(qr)^2$. For fixed nonzero integers $m,n$, if $W=q^m r^n$ is algebraic over $F(X)$, then
$$
a\in F(X,W).
$$

Here is how the missing differential hypothesis in [Larch](LARCH.md) is obtained.

1. Use the arithmetic Jacobian on copies of the broad parameter $X$ as in [Gale](GALE.md). For $Y$ integral over $F[X]$, its denominator has negligible logarithm. For each fixed $b$, translate the chart by the next multiple of $M_0+b$ where $M_0$ is slightly smaller than $M$. The cost of the translated coordinate is at most $\log X-\log M+\epsilon\log M$ with suitable choices. This bounds the denominator of $(M_0+b)DY$ up to an arbitrarily small extra loss, with $D=d/dX$.
2. [Two samples](SigmaBeechPaper.lean) on an affine line clear the slope and a regular extrapolation using the lcm of their denominators up to a fixed factor and the denominator of the extrapolation parameter. At each prime, omitting the one sample with least denominator exponent gives a bound by the product of the others. Averaging over arbitrarily many fixed samples removes this loss.
3. A [translation argument](SigmaWalnutPaper.lean#L713) now gives [the same saving](SigmaWalnutPaper.lean#L795) for every element $z$ of the entire integral span of the derivatives,
$$
\log\operatorname{den}(z)\le \log X-\log M+o(\log M).
$$
4. [Exponentiate the normalized logarithm](SigmaChestnutPaper.lean) of the usual absolute value. For nonzero $z$ this gives $v(z)v(X)>1$. In a fixed integral basis all elements have a common upper bound for normalized denominator size. Applying that bound to all powers forces the denominators to have negligible logarithm.
5. [Apply the trace and gcd argument](SigmaPoplarPaper.lean#L547) in the actual finite extension. The only units of the ring of sequences with negligible logarithmic denominator are in $F$. Finally [Bay's exclusion](SigmaBayIndependent.lean) and algebraic exchange rule out $a\in\operatorname{acl}(F(X))$ at a sampled start, and also handle monomials with one exponent zero.

## Verification

The five combined files passed individual Lean 4.34.1 compilation and kernel replay, with 171 axiom reports. The first two, [Larch](SigmaLarchPaper.lean) and [Beech](SigmaBeechPaper.lean), use Mathlib alone. The other three use the existing OpenAI Math development. With the [pinned versions](README.md#reproduction), the following command rechecks the 916 OpenAI Math modules and the 2,572 selected application modules.

~~~sh
python3 -u check_poplar.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 4
~~~
