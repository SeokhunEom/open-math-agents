# Long intervals of bounded repeated part

Let $x_0>1$ and $x_{i+1}=\sigma(x_i)-1$. Suppose each unitary divisor of every term is $0,1,4$ or $9\bmod12$, and that no term is squarefree. This is the counterexample hypothesis for [Erdős 409, R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2). Put
$$
 t_i=x_i/\operatorname{rad}(x_i),\qquad b_i=\gcd(x_i,t_i^2).
$$

## Result

Suppose that for a fixed $B$ there are arbitrarily long intervals on which $t_i\le B$. The values between these intervals are unrestricted. By [**SigmaGannet.direct**](SigmaGannetAll.lean#L755), there exists a uniformly recurrent word $c$ on squares between $2$ and $B^2$. Each of its prefixes occurs arbitrarily late in $b$ inside such intervals. The following alternative holds for **every** uniformly recurrent word with these properties.

* Arbitrarily long blocks of $c$ have disconnected [extension graphs](BITTERN.md).
* The word $c$ has a period $d>0$ from the start. Every cyclic rotation passes the arithmetic tests below.

If $t$ is bounded on a tail by any fixed constant, the product of the slopes in the periodic alternative is also [nonintegral](SigmaGannetAll.lean#L608). The theorem allows arbitrary repeated prime exponents and common factors between a letter and the sum of divisors of another letter. The recurrence assumption concerns the selected limit word. The original orbit need not be uniformly recurrent.

## Arithmetic tests

For the block $c_i,\ldots,c_{i+d-1}$ compose the equations
$$
 c_j X_{j+1}=\sigma(c_j)X_j+c_j(\sigma(c_j)-1)
$$
as $D X_{i+d}=A X_i+E$, where $D$ is the product of the letters and $A$ the product of their divisor sums. Put $g=\gcd(A,D)$, $a=A/g$, $h=D/g$. For each rotation of a period in the second alternative,
$$
 a>h,\qquad C=\frac{E}{g c_i}\in\mathbb Z,\qquad
 \gcd(C,ah)=1,\qquad \operatorname{rad}(a-h)\mid C.
$$
Indeed for **any** block, even one with $c_{i+d}\ne c_i$, [the three pairwise gcds](SigmaGannetAll.lean#L326) of $E,A c_i,D c_{i+d}$ coincide. A realization with prime parts larger than both coefficients gives $D c_{i+d}Q=A c_i P+E$, and the primes can be removed in the gcd computations. When $c_{i+d}=c_i$, the common gcd is $g c_i$. [Cancelling it](SigmaGannetAll.lean#L384) gives $h Q=a P+C$. For $p\mid a-h$ a nonzero translation modulo $p$ would hit zero in $p$ consecutive copies, impossible with prime parts larger than $p$. The [translation test](SigmaGannetAll.lean#L434) already applies to that finite number of copies.

## Proof of periodicity

The limit word is obtained by selecting a minimal subsystem of the shift on a finite alphabet. For each prefix and arbitrarily high thresholds we can realize $X_i=c_i P_i$ there with prime parts $P_i$ above the threshold. This is the [finite realization condition](words/SigmaExtensionAll.lean#L328).

If all sufficiently long extension graphs are connected, the [modular paths](words/SigmaExtensionAll.lean#L401) and [bounded return centers](SigmaBitternAll.lean#L497) supply bounded offsets $H_i$ and a common $D_0>0$ independent of the realization. On each sufficiently late part of a finite row, $Y_i=D_0 X_i+H_i$ obeys $c_iY_{i+1}=\sigma(c_i)Y_i$. Select a maximal set of primes dividing $D_0(B^2)!$ whose orders in $Y_i$ become simultaneously arbitrarily high with arbitrarily much room on **both sides** of $i$. This gives [long intervals](SigmaGannetAll.lean#L87) with a common residue modulus for comparing two positions. Pigeonholing the offsets and residues gives [arbitrarily long factors of bounded period](SigmaGannetAll.lean#L155). Uniform recurrence promotes these to [periodicity of the entire limit word](SigmaGannetAll.lean#L286).

This does not exclude the two alternatives or the case of no long bounded intervals.

## Reproduction

~~~sh
python3 check-gannet.py --lean /path/to/lean/bin/lean --mathlib /path/to/mathlib4
~~~

Supply the Lake packages path via `--packages` if needed. Fresh builds with [Lean 4.33.1](checks/gannet-4.33.1.log) and [Lean 4.34.1](checks/gannet-4.34.1.log) each matched 263 axiom reports and passed the kernel checker for all seven modules.
