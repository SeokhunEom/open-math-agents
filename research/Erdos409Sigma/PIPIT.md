# Integral paths in an expanding affine alphabet

This note gives a necessary condition for a counterexample to [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). The order of the affine maps can be arbitrary.

## A uniform finite theorem

Fix a finite set $I$ and natural numbers $B,J$. There is an integer $m$ with the following property. At any integer scale $V\ge m$, take triples of integers $(D_i,A_i,Y_i)$, one per $i\in I$, satisfying

$$
 V\le D_i,\qquad 1\le D_i,A_i\le V^J,\qquad
 0\le Y_i\le V^J,\qquad V D_i^J\le A_i^J.
$$

Assume $\operatorname{rad}(D_i),\operatorname{rad}(A_i)\le B$ and $\gcd(D_i,A_k)=1$ for every $i,k$. Then no word $j_0,\ldots,j_{m-1}$ admits a path of nonnegative integers starting at $1\le X_0\le V^J$ and satisfying

$$
 D_{j_n}X_{n+1}=A_{j_n}X_n+Y_{j_n}\qquad(0\le n<m).
$$

See [Run](SigmaPipitPaper.lean#L24) and [SigmaPipit.uniform](SigmaPipitPaper.lean#L104). The bound is ineffective. It is uniform over the coefficients and the order of the letters.

## Consequence for the divisor-sum iteration

Let $x_0>1$ and $x_{n+1}=\sigma(x_n)-1$. Suppose each unitary divisor of each term is $0,1,4$ or $9$ modulo $12$ and the orbit avoids squarefree terms. In a window starting at $a$ assume that every input $x$ is nonsquare and cube-free with $c(x)=(x/\operatorname{rad}(x))^2\le B$. The existing [window lemma](SigmaBlocksAll.lean#L674) gives $x=c(x)p$ with $p$ prime and coprime to $c(x)$. The resulting cofactor word has the cross-coprimality property for $c$ and $\sigma(c')$.

Fix $d,B,L,J$. Split this word into $m$ consecutive factors with lengths in $[n,Ln]$, using at most $d$ different factors. If $x_a\le 2^{Jn}$, then $\min(n,m)$ is bounded in terms of $d,B,L,J$. [SigmaPipit.direct](SigmaPipitPaper.lean#L313) proves this alternative under the exact starting assumptions of R2.H2. The [representation](SigmaPipitPaper.lean#L191) uses positions inside the window as dictionary entries.

Indeed a single letter acts by $x\mapsto \sigma(c)x/c+\sigma(c)-1$. Composing a factor gives a triple $(D,A,Y)$ with $D$ the product of its cofactors, $A$ the product of their divisor sums, and $0\le Y\le D^4$. For each cofactor $2\le c\le B$ the binomial estimate $2c^B\le(c+1)^B$ gives the required power separation. Use scale $2^n$ and enlarge the height exponent. This leaves open windows with increasingly many distinct factors, as well as the other arithmetic types of terms.

## Why the affine bound holds

Suppose arbitrarily long paths existed at arbitrarily large scales. Pass to a rational ultrapower at diverging scale $V$ and set $H=\log V$. The alphabet is finite, so each fixed position has a limiting letter. For bounded-height elements the growth valuation at a place $\nu$ is the exponential of the ultralimit of $\log |x|_\nu/H$, with value zero at zero. Denote the real growth valuation by $v$ and one finite-place valuation by $w$. A sparse element has negligible logarithmic radical cost relative to $H$.

Set $Z_0=1$, $Z_{n+1}=Z_n D_{j_n}/A_{j_n}$. Then $v(Z_n)\to0$. Pick a recurring letter. Its denominator has bounded prime support and size at least $V$. [Finite support](SigmaNightjarPaper.lean#L294) gives a prime at which that denominator has value strictly below one. All numerators are units there by cross-coprimality. Thus $w(Z_n)\to0$ even when the return gaps have no fixed bound.

The normalized sums are
$$
 Z_n X_n=X_0+\sum_{k<n} Z_{k+1}Y_{j_k}/D_{j_k}.
$$
Integrality implies finite-place vanishing. Positivity keeps the real growth valuation at least one. [Two-place comparison](SigmaNightjarPaper.lean#L173) gives a contradiction. It handles arbitrary coefficients of bounded height from a finite list. Here are the main steps.

1. [Logarithmic coordinates](SigmaOriolePaper.lean#L527) control the derivative at one finite place using the relative Jacobian estimate of OpenAI Math. For a general basis the loss depends only on the basis. For a sparse basis the normalized loss is zero.
2. [Differential descent](SigmaPlumePaper.lean#L662) applies derivations annihilating the slope field. After normalizing one coefficient, differentiation drops its support. This reduces the comparison to algebraic coefficients.
3. [An Euler derivation](SigmaLarkPaper.lean#L580) distinguishes the real growth levels. The neutral sparse elements generate a field on which $v$ is trivial by [isolation of individual terms](SigmaLarkPaper.lean#L263). The complementary logarithmic directions receive rationally independent eigenvalues of negligible height.
4. [Algebraic differential relations](SigmaSparrowPaper.lean#L688) give finite-dimensional differential orbits after clearing denominators. To see why this suffices, take a nonvanishing real prefix above all subsequent individual terms. Successive shifted derivatives remove the tail while preserving the real size of that prefix. They never increase the finite-place valuation. The surviving prefix stays inside a fixed finite-dimensional space over a field on which $w$ is trivial. Its nonzero values there are bounded away from zero, contradicting finite-place vanishing.

## Verification

The six new application modules each compiled and passed an individual kernel replay on Lean 4.34.1 with 193 axiom reports in total. [SigmaSparrowMathlib.lean](SigmaSparrowMathlib.lean) combines the abstract comparison modules for separate use with Mathlib. It passed Lean 4.33.1 and 4.34.1 compilation and independent kernel replay with 73 matching reports. Use this file separately from the main graph.

For a source rebuild of 916 OpenAI Math modules and 2,447 application modules, follow the [pinned setup](README.md#reproduction) and run

~~~sh
python3 -u check_pipit.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~
