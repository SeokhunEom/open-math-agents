# Two consecutive least prime factors

Consider three states in the quintic box

$$X_0=a q^2,\quad X_1=b r^2,\quad X_2=c s^2,\quad X_i\le N^5,$$
$$X_1+1=(a+1)\Phi(q),\quad X_2+1=(b+1)\Phi(r),\quad \Phi(t)=t^2+t+1.$$

All six factors are primes greater than $N$ and $r,s\equiv2\bmod 3$. Prescribe $\min(q,a)$ and $\min(r,b)$. The third state must exist but no observation of that state is prescribed.

For each positive integer $h$, for all sufficiently large $N$, a [list of at most $N^{1/h}$ starting pairs](SigmaProgressionAll.lean#L628) covers every such chain, uniformly in the two observations. This improves our [three-observation result](three-minima/README.md) with an additional dependency, the [joint radical theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/JointRadical.lean) in OpenAI Math.

## A bound on square factors along progressions

[The progression theorem](SigmaProgressionAll.lean#L392) works for all fixed positive integers $m,h$. Let $x\ge0$ and $u\ge1$ be integers. Count the indices $0\le i\le N$ for which

$$0<x+ui\le N^m,\qquad s^2\mid x+ui,\qquad s>N,\qquad s\nmid u$$

for some prime $s$ that may depend on $i$. For all sufficiently large $N$, the count raised to the power $h$ is at most $N$. The threshold depends only on $m,h$.

### The short interval estimate

Fix $M\ge1$. Suppose that $0<x,u\le B^M$ and $B$ is a large integer. We first bound the number of $y=x+uk\le B^M$ with $k>0$ and the same prime square condition, replacing $s>N$ by $s>Bk$. This bound is independent of $B,x,u$.

* Write $z=y/x$ and let $a$ be the reduced numerator. Since $s\nmid x$, we have $s^2\mid a$. Put $w=ka/s$. Then $Bw\le a$, $k\mid w$ and $y\mid xw^2$. The [height calculation](SigmaProgressionAll.lean#L21) is $h(z)=\log a$.
* Take any $4M+2$ ratios $z_i$ with their corresponding $w_i$. Every prime in the numerators or denominators of $z_i$ or $1-z_i$ divides $x u\prod_i w_i$. Thus their [joint radical cost](SigmaProgressionAll.lean#L158) is at most $\log x+\log u+\sum_i\log w_i$.
* Set $\eta=1/(2M)$. We have $(1-\eta)h(z_i)\ge \log w_i+\tfrac12\log B$. On summing, the [excess over the joint radical](SigmaProgressionAll.lean#L265) is at least $\log B$.
* The joint radical theorem over the rationals bounds that excess by a fixed constant away from the zero set of a single nonzero polynomial. Once $\log B$ exceeds that constant, every tuple of ratios is on that zero set. The [combinatorial Nullstellensatz](SigmaProgressionAll.lean#L199) bounds the number of ratios by the degree of the polynomial. This proves the [short interval estimate](SigmaProgressionAll.lean#L280).

### Returning to the original scale

Take $d=2h$, $B=\lfloor N^{1/d}\rfloor$ and $M=2dm$. Then $N^m\le B^M$ for $B\ge2$. Group the indices by $\lfloor Bi/(N+1)\rfloor$. In each [nonempty group](SigmaProgressionAll.lean#L331), use the smallest selected index as the origin. The remaining differences satisfy $Bk\le N<s$. When the group contains two indices we also have $u\le B^M$. The total is at most $CB$ for a fixed $C$. Eventually $(CB)^h\le B^{2h}\le N$.

## Applying it to the missing orientation

When the observations give $(a,b)$, $(a,r)$ or $(q,b)$, use [the previous bounds](three-minima/SigmaThreeMinAll.lean) from a conic or a square root congruence. It remains to treat $(q,r)$.

For fixed $q,r$, take the least possible initial multiplier $a_*$ and denote the corresponding third state by $X_*$. Since $r\equiv2\bmod3$, we have $r\nmid\Phi(q)$. The [spacing identities](SigmaProgressionAll.lean#L441) are

$$a=a_*+r^2 i,\qquad X_2=X_*+\Phi(q)\Phi(r)i.$$

Here $a\le N^3$ and $r>N$, so $0\le i\le N$. The prime $s\equiv2\bmod3$ divides neither cyclotomic factor, while $s^2\mid X_2$. Apply the progression theorem with $m=5$. This proves the [two-base bound](SigmaProgressionAll.lean#L499), and taking a union [over all four orientations](SigmaProgressionAll.lean#L571) proves the result.

## What remains open

[The exact equivalence](SigmaPairTarget.lean#L120) refers to H1 of [PR 288062](https://github.com/lefttosolve2/open-math-agents/pull/288062). It suffices to find fixed $L>0,d\ge0,T$ such that for every $N\ge T$, a common finite list $U$ of pairs of consecutive minima meets every length-$L$ prime chain from the reduction, with $|U|^{d+1}\le N^d$. We may ask for one extra transition so that even a last-edge hit has a third row. Use $h=2(d+1)$ and take the union of starting lists for the pairs in $U$. Every starting pair determines its next two states by prime factorization. The resulting triple list has size raised to $2d+2$ at most $N^{2d+1}$. Projection gives the other direction.

The existence of a common pair list, the growth condition and termination all remain open. The [connection in the reduction](https://github.com/SeokhunEom/open-math-agents/blob/01414a637d4735d3e99e7ecab182231783cce177/reductions/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R3.lean#L222) states the two-observation estimate as a hypothesis so it compiles in the catalog environment. The supplementary proof here discharges it with Lean 4.34.1. The two-observation theorem is not needed for the [Mathlib-only proof of H2](three-minima/README.md).

## Verification

Follow the [reproduction instructions](README.md#reproduction) for Lean 4.34.1. The [progression checks](checks/SigmaProgressionAll.axioms.txt), [equivalence check](checks/SigmaPairTarget.axioms.txt) and [kernel replay](checks/replay-progression.log) record the verified statements and source hashes.
