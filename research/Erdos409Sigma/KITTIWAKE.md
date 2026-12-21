# Slopes in long quartic paths

[**SigmaKittiwake.fourth**](SigmaKittiwakePaper.lean#L304) gives a slope of size $O(|L|^{1/4+\varepsilon})$ for each fixed $\varepsilon>0$ in a sufficiently long integral quartic path with the prime samples specified below. The path length is independent of $L$. This is a lemma for [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). The general prime chains and termination remain open.

## Statement

Write $\Phi(x)=x^2+x+1$. Take pairs of integral polynomials $(Q_i,A_i)$ of respective degrees one and two, with leading coefficients $c_i,b_i$. Suppose $b_i c_i^2=L$ throughout and that consecutive pairs satisfy the polynomial identity
$$
  A_{i+1} Q_{i+1}^2=(A_i+1)\Phi(Q_i)-1.
$$
At a common nonnegative integer $t$ put $q_i=Q_i(t)$ and $a_i=A_i(t)$. Both are primes. Require
$$
  q_i\equiv 2\bmod 3,\quad a_i\equiv 1\bmod 3,\quad a_i\ge3,\quad
  (q_i,c_i)=1,\quad |L|<\min(q_i^2,a_i^2).
$$
See [Point and Path](SigmaPetrelPaper.lean#L311) for the precise hypotheses.

Let $k$ be a positive integer. On sites $0,\ldots,3600k+1$ there is an index $4\le i\le3600k$ with
$$
  |c_i|^{4k}\le C^k |L|^{k+1},\qquad
  C=\operatorname{cap}(48\cdot3^{30})^3,\qquad
  \operatorname{cap}(B)=4(2000 B^4)^2.
$$
For example, $k=5$ gives exponent $3/10$, below the [earlier $67/216$ estimate](JUNIPER.md#the-new-quartic-estimate). That estimate takes only seven sites. The new argument uses a long path to control the cost of one seven-site window.

## Proof

1. Put $g_i=\gcd(|c_i|,|c_{i+1}|)$ and let $D_i$ be the product of numerator and denominator of $g_{i+1}/g_i$ in lowest terms. At each prime $p$, [once the order of $g_i$ increases](SigmaPetrelPaper.lean#L389), the order at every later index is at least the new value. The products of the numerators and denominators therefore divide the last and first gcds respectively. As both endpoint squares divide $|L|$, [the product of all $D_i$ divides $|L|$](SigmaPetrelPaper.lean#L547).

2. On a window of seven sites, renumbered from zero, put $D=\prod_{i=0}^4 D_i$ and $M=(3D)^{10}$. Write $c,d,r$ for three successive slopes, $x,y,n$ for the corresponding base primes, and
$$
 z=dx-cy,\quad Z=ry-dn,\quad R=2z+d,\quad S=2Z+r,\quad
 u=z^2+dz+d^2,\quad U=Z^2+rZ+r^2.
$$
For any edge after the first, let $F$ be the order at $p$ of its slope gcd and $\ell=v_p(L)$. [Twice the order of the norm](SigmaGannetPaper.lean#L457) lies between $\max(4F,8F-\ell)$ and that value plus $4v_p(3D)$. Combining this with the relations between consecutive edges gives [a common multiplier](SigmaGannetPaper.lean#L549). In particular $U$ divides each of $Mu$, $M(rR+cZ)$ and $M((Z+r)R-cr)$ for the interior indices used below.

3. Starting at either $i=2$ or $i=3$, [use the multiplier on consecutive edges](SigmaFulmarPaper.lean#L178) to produce integers $m,\alpha,\beta,h$ with $m,h>0$. Write $P=2M$. The absolute values of all five coefficients are at most $48M^3$, and
$$
 PR=\alpha S+\beta r,\qquad Pu=mU,\qquad
 P^2(S^2-Sd+d^2)=hU.
$$
Eliminating $R,d$ by $4u=R^2+3d^2$ and $4U=S^2+3r^2$ gives a [homogeneous quartic](SigmaFulmarPaper.lean#L255) in $S,r$. If all its coefficients vanish then [necessarily $m=3P$](SigmaFulmarPaper.lean#L283), so $u=3U$. This [cannot happen twice in succession](SigmaKittiwakePaper.lean#L114). The interior slopes have the same order at three and each norm has twice that order or one more.

4. At a nondegenerate index, the rational root bound [gives $U E=A r^2$](SigmaFulmarPaper.lean#L512) with $1\le A,E\le\operatorname{cap}(48M^3)$. The double root relations at the second edge imply [$r^4\mid L A^2 E$](SigmaKittiwakePaper.lean#L28). Hence [one of slopes 4 and 5](SigmaKittiwakePaper.lean#L185) satisfies $|r|^4\le |L| C D^{720}$.

5. Take $720k$ windows starting at $0,5,10,\ldots,5(720k-1)$. Their five-factor products use disjoint sets of changes. By step 1 [one has $D^{720k}\le |L|$](SigmaKittiwakePaper.lean#L243). Raise the bound from step 4 to the power $k$.

## Verification

The four new Lean files compiled and passed kernel replay individually with 135 matching axiom reports on Lean 4.33.1 (Mathlib 0df444a360eaa60ab8c11dca51a86af692955474) and 4.34.1 (Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612). The [reproduction script](check_kittiwake.py) rebuilds 25 modules in an empty directory with only Lean and a built Mathlib checkout as prerequisites.

~~~sh
python3 -u check_kittiwake.py --lean /path/to/toolchain/bin/lean \
  --mathlib /path/to/mathlib4
~~~

If the Mathlib dependencies are in a sibling package directory, pass the directory containing the packages with `--packages`.
