# Strict growth beyond the fifth power for Erdős 409

Let $x_0>1$ and $x_{j+1}=\sigma(x_j)-1$. Assume that every unitary divisor of every term is congruent to $0,1,4$ or $9$ modulo $12$. The question in [R2.H2](https://lefttosolve.com/p/Erdos409.erdos_409.variants.sigma_termination.R2.H2) asks whether some term is squarefree.

## Result

[**SigmaCondor.strict_growth**](SigmaCondorPaper.lean#L134) proves that if no term is squarefree, then there exist integers $d>0$ and $T$ such that

$$
  x_j^d>j^{5d+1}\qquad (j\ge T).
$$

In particular, [**every** fixed multiple](SigmaCondorPaper.lean#L142) of $j^5$ is eventually exceeded. The exponent gain $1/d$ can depend on the starting value. The previous [uniform result](QUINTIC.md) treated exponents strictly below five.

Two equivalent formulations of R2.H2 now follow.

* [**SigmaCondor.target_iff_upper**](SigmaCondorPaper.lean#L335) identifies R2.H2 with [R2.H2.R3.H1](https://github.com/lefttosolve2/open-math-agents/pull/265550) alone. For each admissible orbit and each natural $C$, there must be a $j$ with $C x_j<j^5$. The separate finite hitting-set hypothesis in that reduction can be omitted.
* [**SigmaCondor.target_iff_returns**](SigmaCondorPaper.lean#L346) shows that it suffices to have arbitrarily large $j$ with $x_j^d\le j^{5d+1}$ for each fixed positive $d$.

For the reverse implications a squarefree hit on an admissible orbit forces a prime hit, after which the orbit is constant. **The required upper estimate remains open.**

## Proof of the growth bound

Suppose the estimate fails. [Sail](SAIL.md) supplies a sample of short runs at many starting indices per level. The mixed shapes include a prime times one prime square, a fourth power, or two prime squares. [Orchid](ORCHID.md), [Zinnia](ZINNIA.md) and [Eagle](EAGLE.md) give a finite basis and a listed description of the state and all its divisors over a power-length prefix. Here a short offset grows more slowly than any fixed positive power of the level.

1. [**Return of the entire divisor set**](SigmaEgretPaper.lean#L426). Label the basis using positions of divisors, counting a successor as a divisor of itself. Find a positive short shift $h$ with identical program and labels. Each basis value at the second start is the value of a divisor at the first start, at its labelled position plus $h$. This gives a matrix $C$. Both sets of divisor rows at the overlap display precisely the same integers. Linear independence over table constants separates their union, so the matrix takes one set bijectively to the other. The state transforms by the same matrix.
2. [**A common recurrence**](SigmaIbisPaper.lean#L318). The iterates of the dual matrix on the vector of basis values satisfy a dependence of bounded order. Pairing with every row gives the same recurrence along the shift. The bounded integer [recurrence theorem](SigmaRecurrenceQuasiPolynomial.lean) produces polynomial values on each phase of a common period $n$. Its length requirements are subpower, even after allowing for all possible orders. This applies to the state and every divisor.
3. [**An unordered list suffices**](SigmaKitePaper.lean#L249). If a row $A$ is a divisor of the state $X$ at each sample, the product of $X-AQ$ over possible complements $Q$ vanishes at every sample. Beyond its degree bound this is a polynomial identity, so some factor is identically zero. Likewise the unit and $X$ itself occur in the list. Removing them yields $Y=X+\sum A$ for the next state $Y$. No consistent ordering of prime factors has been assumed.
4. [**A translated cycle is impossible**](SigmaLoonPaper.lean#L235). Suppose each step adds at most $b$ such rows and every nontrivial integer divisor exceeds $p+1$ on samples $0,\ldots,p$. For $X=AQ$ a constant $Q$ is positive, so the leading coefficient can only increase in absolute value. After $n$ steps the state polynomial is $X_0(t+1)$, with the same leading coefficient as $X_0$. Consequently all constant complements disappear. In degree one below the top, a complement of degree at least two contributes zero. A linear complement contributes the reciprocal of its slope after normalization. A positive integral slope $k<p$ would give a value divisible by $k+1$ at $t=Q(0)\bmod(k+1)$, contradicting roughness. Thus each contribution is at most $1/p$. Telescoping the next coefficient across translation gives
$$
 p\deg X_0\le nb .
$$
Strict increase gives $\deg X_0>0$. Taking $b=32$ and $p=32n+1$ is a contradiction.

## Verification

[SigmaKiteMathlib.lean](SigmaKiteMathlib.lean) is the standalone Mathlib-only proof of the polynomial obstruction in steps 3 and 4. It passed compilation and kernel replay on Lean 4.33.1 and 4.34.1 with 26 identical axiom reports. Use it separately from the split modules.

The five new application modules passed individual Lean 4.34.1 compilation and kernel replay with 72 axiom reports. The growth theorem uses OpenAI Math in the [pinned setup](README.md#reproduction). To rebuild the 916 library modules and 2,603 application modules and replay them, run

~~~sh
python3 -u check_condor.py --oai-root /path/to/math/lean \
  --lean /path/to/lean-4.34.1/bin/lean --mathlib /path/to/mathlib4 --jobs 2
~~~
