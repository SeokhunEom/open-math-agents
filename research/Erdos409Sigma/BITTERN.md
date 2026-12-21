# Bounded gaps force disconnected extension graphs

Let $x_0>1$ and $x_{i+1}=\sigma(x_i)-1$. Suppose every unitary divisor of every term is congruent to $0,1,4$ or $9\bmod12$. This is the hypothesis of [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). Write
$$
 t_i=x_i/\operatorname{rad}x_i,\qquad c_i=t_i\operatorname{rad} t_i .
$$
The second quantity is the product of the full prime powers in $x_i$ of exponent at least two.

## Orbit result

Assume that no term is squarefree and that $t_i$ is bounded on a tail. For either sequence $t$ or $c$, suppose that **for each length $n$**, every sufficiently late block of length $n$ occurs with bounded gaps. Then **arbitrarily long blocks have disconnected two-sided extension graphs** in the recurrent language. This is [**SigmaBittern.direct**](SigmaBitternOrbit.lean#L218). It holds at every starting index and uses no bound on the number of different blocks or the exponents of repeated primes.

Here are the exact conventions.

* [Bounded gaps](SigmaBitternAll.lean#L34) means that for each $n$ there exist $A,L$ such that every length-$n$ block starting at $i\ge A$ also occurs at some $k\in[j,j+L]$ for every $j\ge A$. Both $A$ and $L$ may depend on $n$. This allows an initial block of each length that never recurs.
* For a block $w$, put an edge from a left letter $u$ to a right letter $v$ when $uwv$ occurs arbitrarily late. Only incident vertices count. [A split](SigmaBitternAll.lean#L45) colors the two vertex sets so the endpoints of every edge have the same color and both colors occur. The formal statement gives agreement on all sufficiently late occurrences. For finite alphabets these descriptions agree.

In particular, bounded ratios with bounded gaps and connected graphs at all sufficiently large lengths imply a squarefree term. Unbounded ratios, failure of bounded gaps, and arbitrarily long splits remain open.

## An affine recurrence theorem

[**SigmaBittern.dichotomy**](SigmaBitternAll.lean#L816) only imports Mathlib. Suppose positive integers $X_i$ and natural numbers $c_i$ satisfy
$$
 g(c_i) X_{i+1}=a(c_i) X_i+b(c_i),\quad
 0<g(c_i)<a(c_i)\le B,\quad 0\le b(c_i)\le B .
$$
Equal residues of $X_i$ modulo a fixed $M>0$ must give equal letters. For each prime $p>B$, suppose $p\nmid X_i$ after a cutoff depending on $p$. If the letters have bounded gaps in the sense above, they are eventually periodic or have arbitrarily long splits.

1. For each $p>B$, a step acts by a permutation of $\mathbb F_p$. After the avoidance cutoff, take the sets of residues at occurrences of each recurrent block. Choose a recurrent block with the fewest residues. Every sufficiently long late block contains this block, so its state set has the same minimum size. The sets then [move bijectively](SigmaBitternAll.lean#L247) under each step. Their means exist in the field because zero is absent. The means obey the affine equations.
2. Suppose splits are absent for all lengths at least $m$. Any solution of these equations readable from a long block can be [read from $m$ letters](SigmaBitternAll.lean#L108) after a further cutoff. Indeed, a dependence on the last letter would give a right coloring by equality to a particular value. The same coloring is readable on the left by the forward equation. Bounded gaps transfer the equations for length $m+1$ back to a common cutoff independent of $p$.
3. Each late $m$-block returns within a bounded positive distance. Compose the steps up to such a return as $vX_{i+d}=uX_i+w$ with $0<v<u$. Its mean must be the fixed point $-w/(u-v)$ modulo $p$. There is a common multiple $D$ of the bounded differences $u-v$. The bounded integers $H_i=Dw/(u-v)$ then satisfy $g(c_i)H_{i+1}+D b(c_i)=a(c_i)H_i$ exactly, by reduction at arbitrarily large primes. Thus [the sequence $Y_i=DX_i+H_i$](SigmaBitternAll.lean#L527) obeys a homogeneous recurrence.
4. Among primes dividing $DM$, select a maximal subset whose orders in $Y_i$ become simultaneously arbitrarily large arbitrarily late. On [arbitrarily long intervals](SigmaBitternAll.lean#L672) those orders stay high because they drop by at most $B$ per step. Maximality bounds the remaining orders by a constant $C$. On such intervals equality of $H$ and of $Y$ modulo $(DM)^{C+DM}$ at two positions [propagates equality of the letters](SigmaBitternAll.lean#L733). Along a match, $Y_iY_{j+t}=Y_jY_{i+t}$. For the low orders one can cancel with bounded loss. For the high orders the required congruences hold automatically.
5. Pigeonholing the bounded pairs gives [arbitrarily long periodic segments with bounded period](SigmaBitternAll.lean#L785). Apply bounded gaps at one more than this period bound to obtain [eventual periodicity](SigmaBitternAll.lean#L805).

For the sigma iteration, a [late bounded tail](SigmaPloverPaper.lean#L144) factors as $x_i=c_i P_i$ with $P_i$ an unbounded prime tending to infinity. The letter $c_i$ is read by taking the gcd with a fixed factorial and
$$
 c_i x_{i+1}=\sigma(c_i)x_i+c_i(\sigma(c_i)-1).
$$
The [separation lemma](SigmaPuffinPaper.lean#L100) rules out eventual periodicity. The [inverse](SigmaBitternOrbit.lean#L151) $c\mapsto c/\operatorname{rad}c$ recovers $t$.

## Reproduction

~~~sh
python3 check-bittern.py --lean /path/to/lean/bin/lean --mathlib /path/to/mathlib4
~~~

Pass the Lake packages directory via `--packages` if it lies outside the Mathlib checkout. The checker builds the five dependencies and both new files in an empty directory, matches 233 axiom reports and runs the kernel checker on each module. Both [Lean 4.33.1](checks/bittern-4.33.1.log) and [Lean 4.34.1](checks/bittern-4.34.1.log) passed.
