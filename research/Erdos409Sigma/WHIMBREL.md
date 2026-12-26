# The three-prime obstruction below seventh-power growth

Let $x_j$ be the orbit of $n>1$ under $x\mapsto\sigma(x)-1$. Assume every unitary divisor of every term is congruent to 0, 1, 4 or 9 modulo 12.

[SigmaFrith.seventh](SigmaFrithAll.lean#L545) gives three alternatives.

* Some term is squarefree.
* For each fixed integer $d>0$, eventually $x_j^d>j^{7d-1}$.
* A [three-prime obstruction](SigmaFrithAll.lean#L528) occurs at arbitrarily small positive tolerances in a common ultrafilter.

## What the third alternative requires

A return below one of those powers at arbitrarily large indices gives [a sample](SigmaMarshAll.lean#L231) with $M=H^{32d}$ and $H$ consecutive terms bounded by $M^7$, all of whose prime factors exceed $M$. The [copying argument](SigmaSoundingAll.lean#L310) puts the witnesses for different tolerances on the same scale.

At each tolerance $0<\varepsilon<1$, a selected term and its successor have the form

$$x_P=a(qr)^2,\qquad x_{P+1}=b y^2.$$

Here $a,q,r$ are distinct primes above $M$, $a\equiv1\pmod{12}$, and $q,r\equiv2\pmod3$. The successor has a prime square factor with $y>M$. The input is [broad](SigmaFrithAll.lean#L319) over the scale. The derivation in [Drift](SigmaFrithAll.lean#L418) fixes the chosen field $J$, normalizes $Dq=q$, and has $D(Dr/r)\ne0$.

An additional [correction](SigmaFrithAll.lean#L426) is necessary. For some integers $m,n$, not both zero, with $|m|,|n|\le2700$, there is a nonzero $z$ such that $q^m r^n/z$ is algebraic over $J$, $z$ generates the same algebraic closure over $J$ as $q$, and $h(z)\le C\varepsilon\log M$. The constant $C$ is independent of the tolerance. The [uniform estimate](SigmaLagoonAll.lean#L53) uses the [degree and cost bounds](SigmaEstuaryAll.lean#L11) at width 8.

This trichotomy leaves the obstruction and the fast-growth case unresolved.

## Reproduction

Using the [pinned dependencies](README.md#reproduction), run

~~~sh
python3 -u check_whimbrel.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~

The [independent run](checks/whimbrel.log) rebuilt and replayed 916 OpenAI Math modules and all 2,608 selected applications with Lean 4.34.1. It checked 76 new axiom reports in the five added bundles.
